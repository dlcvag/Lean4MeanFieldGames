#!/usr/bin/env python3
"""A live dashboard of the project, in the browser.

Serves `index.html` and `/api/state`, a JSON snapshot of: the build slot and the commands waiting for
it, Lean files compiling, `lake` builds, `mfg.py` landings, checks, audits and delegations in
progress, the work queue of `mfg.py run`, `main`'s recent commits,
branches not merged into `main` and worktrees, free disk space, recent logs under `~/WorkLocal/lean4mfg/`, and
the project statistics of `.claude/skills/project-stats`. The statistics take about 25 seconds, so a
background thread refreshes them every few minutes; everything else is read on each request.
`/api/history` (and `/api/history.csv`) is the project's growth, day by day, from `main`'s Git
history (`history.py`), refreshed every ten minutes: with merges and audits per day, and the counts of
worktrees and branches, which each refresh samples into `~/WorkLocal/lean4mfg/dashboard/samples.jsonl`.

It changes nothing in the repository: it reads files and runs `ps`, `lsof`, `git` and the statistics script. It
listens on 127.0.0.1 only, and it serves only its page and the snapshot. Standard library only.

usage: python3 tools/dashboard/server.py [port]     (default: $PORT, else 8777)
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import buildlock  # noqa: E402
import workqueue  # noqa: E402

sys.path.insert(0, str(HERE))
import history  # noqa: E402

WORK = Path.home() / "WorkLocal" / "lean4mfg"
LOG_DIRS = (WORK / "logs", WORK / "claude-scripts" / "out")
STATS = ROOT / ".claude" / "skills" / "project-stats" / "scripts" / "stats.py"
STATS_EVERY = 180  # seconds between refreshes of the statistics
BRANCHES_EVERY = 60  # seconds between refreshes of the branches and worktrees
LOG_HOURS = 6  # show logs changed within this many hours

_stats: dict = {"data": None, "at": None, "error": None, "running": False}
HISTORY = history.History(ROOT)


def run(args: list[str], cwd: Path | None = None, timeout: float = 20) -> str:
    try:
        return subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=timeout).stdout
    except (OSError, subprocess.SubprocessError) as exc:
        return f"__error__ {exc}"


def stats_loop() -> None:
    while True:
        _stats["running"] = True
        out = run(["nice", "-n", "15", sys.executable, str(STATS), "--json"], cwd=ROOT, timeout=600)
        try:
            _stats["data"] = json.loads(out)
            _stats["error"] = None
            _stats["at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
        except ValueError as exc:
            _stats["error"] = f"{exc}: {out[:300]}"
        _stats["running"] = False
        time.sleep(STATS_EVERY)


def etime_seconds(text: str) -> int:
    """`ps` elapsed time, `[[dd-]hh:]mm:ss`, in seconds."""
    days = 0
    if "-" in text:
        d, text = text.split("-", 1)
        days = int(d)
    parts = [int(p) for p in text.split(":")]
    while len(parts) < 3:
        parts.insert(0, 0)
    h, m, s = parts
    return days * 86400 + h * 3600 + m * 60 + s


SHELL = re.compile(r"^(/bin/|/usr/bin/)?(ba|z)?sh(\s|$)")


def processes() -> list[dict]:
    """Running processes, without shell wrappers, which repeat their child's command line."""
    rows = []
    for line in run(["ps", "-ww", "-eo", "pid,etime,pcpu,rss,command"]).splitlines()[1:]:
        parts = line.split(None, 4)
        if len(parts) < 5 or SHELL.match(parts[4]):
            continue
        pid, et, cpu, rss, cmd = parts
        rows.append({"pid": int(pid), "secs": etime_seconds(et), "cpu": float(cpu),
                     "rss_mb": int(rss) // 1024, "cmd": cmd})
    return rows


def cwd_of(pids: list[int]) -> dict[int, str]:
    if not pids:
        return {}
    out = run(["lsof", "-a", "-d", "cwd", "-F", "pn", "-p", ",".join(str(p) for p in pids)])
    res: dict[int, str] = {}
    cur = None
    for line in out.splitlines():
        if line.startswith("p"):
            cur = int(line[1:])
        elif line.startswith("n") and cur is not None:
            res[cur] = line[1:]
    return res


def short_place(path: str) -> str:
    """A folder in a few words: a worktree, a delegated clone, this repository, or a sibling."""
    if not path:
        return ""
    home = str(Path.home())
    for prefix, label in ((str(WORK / "worktrees") + "/", "worktree "),
                          (str(WORK / "delegated") + "/", "clone "),
                          (str(ROOT), ROOT.name),
                          (str(ROOT.parent) + "/", "")):
        if path.startswith(prefix):
            return label + path[len(prefix):]
    return path.replace(home, "~")


def purpose_of(cmd: str) -> str:
    # `ps` prints the arguments without their quotes, so the purpose runs up to " -- ".
    m = re.search(r"--purpose (.*?) -- ", cmd)
    return m.group(1).strip("'\"") if m else ""


MFG_JOB = re.compile(r"mfg\.py['\"]? (land|check|refresh|audit-collect|dispatch|dispatch-audit|"
                     r"delegate|export|collect|refute)\b")


def activity() -> dict:
    procs = processes()
    lake = [p for p in procs if re.search(r"(^|/)lake (build|env)", p["cmd"])]
    lean = [p for p in procs if re.search(r"(^|/)lean (?!--server)", p["cmd"]) and ".lean" in p["cmd"]]
    # A `with-slot --light` or `--records` holds another lock, and doesn't wait for the slot.
    waiters = [p for p in procs if " with-slot " in p["cmd"] and "mfg.py" in p["cmd"]
               and not re.search(r" with-slot .*?(--light|--records)\b", p["cmd"].split(" -- ")[0])]
    jobs = [p for p in procs if MFG_JOB.search(p["cmd"])]
    codex = [p for p in procs if re.search(r"(^|/)codex (exec|e) ", p["cmd"])]
    cwds = cwd_of([p["pid"] for p in lake + waiters + jobs + codex])

    lock = buildlock.holder()
    if lock:
        try:
            since = datetime.strptime(lock["since"], "%Y-%m-%d %H:%M:%SZ").replace(tzinfo=timezone.utc)
            lock["secs"] = int((datetime.now(timezone.utc) - since).total_seconds())
        except (KeyError, ValueError):
            lock["secs"] = None
        lock["alive"] = any(p["pid"] == lock.get("pid") for p in procs)
        lock["place"] = short_place(lock.get("cwd", ""))
        lock.pop("token", None)
    holder = lock.get("pid") if lock else None

    queue = sorted(({"pid": p["pid"], "secs": p["secs"], "purpose": purpose_of(p["cmd"]),
                     "place": short_place(cwds.get(p["pid"], ""))}
                    for p in waiters if p["pid"] != holder), key=lambda r: -r["secs"])
    compiling = []
    for p in lean:
        m = re.search(r"\s(\S+\.lean)\b", p["cmd"])
        f = m.group(1) if m else p["cmd"][-80:]
        compiling.append({"pid": p["pid"], "secs": p["secs"], "cpu": p["cpu"], "rss_mb": p["rss_mb"],
                          "file": short_place(f) if f.startswith("/") else f})
    compiling.sort(key=lambda r: -r["secs"])
    builds = [{"pid": p["pid"], "secs": p["secs"], "cmd": re.sub(r"^.*?lake ", "lake ", p["cmd"])[:160],
               "place": short_place(cwds.get(p["pid"], ""))} for p in lake]
    running = [{"pid": p["pid"], "secs": p["secs"],
                "cmd": re.sub(r"^.*?mfg\.py['\"]? ", "mfg.py ", p["cmd"])[:200],
                "place": short_place(cwds.get(p["pid"], ""))} for p in jobs]
    agents = [{"pid": p["pid"], "secs": p["secs"], "place": short_place(cwds.get(p["pid"], ""))}
              for p in codex]
    return {"lock": lock, "queue": queue, "compiling": compiling, "builds": builds,
            "jobs": running, "codex": agents}


def git_state() -> dict:
    commits = []
    for line in run(["git", "log", "-15", "--format=%h%x09%cI%x09%s", "main"], cwd=ROOT).splitlines():
        parts = line.split("\t", 2)
        if len(parts) == 3:
            commits.append({"sha": parts[0], "when": parts[1], "subject": parts[2]})
    ahead = run(["git", "rev-list", "--count", "origin/main..main"], cwd=ROOT).strip()
    dirty = [l for l in run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT).splitlines() if l]
    return {"commits": commits, "ahead": ahead, "dirty": dirty}


_branches: dict = {"data": None, "at": None}


def branches() -> dict:
    """Local branches with commits `main` lacks, and worktrees with uncommitted files. Git can't
    tell whether such a branch still needs merging: its work may have reached `main` another way."""
    git = ["git", "--no-optional-locks"]  # So that `git status` writes nothing.
    trees, path = {}, None
    for line in run(git + ["worktree", "list", "--porcelain"], cwd=ROOT).splitlines():
        if line.startswith("worktree "):
            path = line[len("worktree "):]
            trees[path] = ""
        elif line.startswith("branch refs/heads/") and path:
            trees[path] = line[len("branch refs/heads/"):]
    dirty = {}
    for p in trees:
        out = run(git + ["status", "--porcelain"], cwd=Path(p), timeout=60) if Path(p).is_dir() else "__error__"
        dirty[p] = None if out.startswith("__error__") else len(out.splitlines())
    where = {b: p for p, b in trees.items() if b}
    fmt = "%(refname:short)%09%(ahead-behind:main)%09%(committerdate:iso-strict)%09%(subject)"
    out = run(git + ["for-each-ref", "--no-merged=main", "--sort=-committerdate",
                     f"--format={fmt}", "refs/heads"], cwd=ROOT)
    if out.startswith("__error__"):
        return {"error": out, "unmerged": [], "worktrees": len(trees), "idle": []}
    unmerged = []
    for line in out.splitlines():
        name, counts, when, subject = line.split("\t", 3)
        ahead, behind = (int(n) for n in counts.split())
        p = where.get(name)
        unmerged.append({"name": name, "ahead": ahead, "behind": behind, "when": when,
                         "subject": subject, "place": short_place(p) if p else "",
                         "dirty": dirty.get(p) if p else None})
    names = {u["name"] for u in unmerged}
    main_tree = next(iter(trees), None)  # Git lists the main checkout first.
    idle = [{"name": b or "(detached)", "place": short_place(p), "dirty": dirty[p]}
            for p, b in trees.items() if b not in names and p != main_tree]
    return {"unmerged": unmerged, "worktrees": len(trees), "idle": idle}


def branches_loop() -> None:
    while True:
        try:
            _branches["data"] = branches()
        except (OSError, ValueError) as exc:
            _branches["data"] = {"error": str(exc), "unmerged": [], "worktrees": 0, "idle": []}
        _branches["at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
        time.sleep(BRANCHES_EVERY)


def disk() -> dict:
    u = shutil.disk_usage(str(Path.home()))
    return {"free_gb": round(u.free / 2**30, 1), "total_gb": round(u.total / 2**30, 1)}


def logs() -> list[dict]:
    now = time.time()
    files = []
    for d in LOG_DIRS:
        if d.is_dir():
            files += [f for f in d.iterdir() if f.is_file() and f.suffix in (".out", ".log")
                      and now - f.stat().st_mtime < LOG_HOURS * 3600 and f.stat().st_size > 0]
    files.sort(key=lambda f: -f.stat().st_mtime)
    res = []
    for f in files[:8]:
        try:
            with open(f, "rb") as fh:
                fh.seek(max(0, f.stat().st_size - 4000))
                tail = fh.read().decode("utf-8", "replace").splitlines()[-8:]
        except OSError:
            continue
        res.append({"name": f.name, "age": int(now - f.stat().st_mtime), "tail": tail})
    return res


def work_queue() -> dict:
    try:
        return workqueue.summary()
    except (OSError, ValueError) as exc:
        return {"error": str(exc), "jobs": [], "finished": [], "scheduler": None}


def other_locks() -> dict:
    """The light build place and the records lock, with who waits for each, and which replay a
    landing would run now. Read only."""
    found = {}
    for kind in ("light", "records"):
        every = [{**{k: v for k, v in h.items() if k != "token"},
                  "place": short_place(h.get("cwd", ""))} for h in buildlock.holders(kind=kind)]
        holder = every[0] if every else None
        waiting = [{"purpose": purpose_of(w.get("command", "")), "since": w.get("since", "")}
                   for w in buildlock.waiting(kind=kind)]
        found[kind] = {"holder": holder, "holders": every, "waiting": waiting}
    try:
        import mfg
        mode, why = mfg.landing_replay_mode()
        last = mfg.last_full_replay()
        found["replay"] = {"mode": mode, "why": why, "last_full": (last or {}).get("at", ""),
                           "quarantined": mfg.quarantine_text() is not None}
    except Exception as exc:
        found["replay"] = {"mode": "?", "why": str(exc), "last_full": "", "quarantined": False}
    return found


def attention() -> list[str]:
    """What needs a person, as `mfg.py attention` lists it. Read only, like the rest of this."""
    try:
        import mfg
        return mfg.attention(ROOT)
    except Exception as exc:  # The dashboard shows what it can.
        return [f"The attention list couldn't be read: {exc}"]


def state() -> dict:
    return {"now": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "attention": attention(), "locks": other_locks(),
            "activity": activity(), "work_queue": work_queue(), "git": git_state(),
            "branches": _branches["data"], "branches_at": _branches["at"], "disk": disk(), "logs": logs(),
            "stats": _stats["data"], "stats_at": _stats["at"], "stats_error": _stats["error"],
            "stats_running": _stats["running"]}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args) -> None:
        pass

    def send(self, code: int, body: str, ctype: str) -> None:
        data = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self) -> None:
        if self.path.startswith("/api/history.csv"):
            self.send(200, history.to_csv(HISTORY.data or {}), "text/csv; charset=utf-8")
        elif self.path.startswith("/api/history"):
            self.send(200, json.dumps({"history": HISTORY.data, "error": HISTORY.error,
                                       "running": HISTORY.running}), "application/json")
        elif self.path.startswith("/api/state"):
            try:
                self.send(200, json.dumps(state()), "application/json")
            except Exception as exc:  # noqa: BLE001  The page shows the error and keeps polling.
                self.send(500, json.dumps({"error": str(exc)}), "application/json")
        elif self.path in ("/", "/index.html"):
            self.send(200, (HERE / "index.html").read_text(encoding="utf-8"), "text/html; charset=utf-8")
        else:
            self.send(404, "not found", "text/plain")


def main() -> None:
    port = int(sys.argv[1]) if len(sys.argv) > 1 else int(os.environ.get("PORT", "8777"))
    threading.Thread(target=stats_loop, daemon=True).start()
    threading.Thread(target=branches_loop, daemon=True).start()
    HISTORY.start()
    print(f"Lean4MFG dashboard on http://127.0.0.1:{port}", flush=True)
    ThreadingHTTPServer(("127.0.0.1", port), Handler).serve_forever()


if __name__ == "__main__":
    main()
