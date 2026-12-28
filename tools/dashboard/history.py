"""The project's growth over time, read from `main`'s Git history, for the dashboard.

For each day since the first commit, it takes the last commit on `main` that day (following first
parents, so a landing counts on the day it landed) and measures, from that commit's tree alone:

* lines of Lean, by library (`lean/<Library>/`), papers (`lean/Papers/` and `examples/*/lean/`) and
  challenges (`Challenges/` and `examples/*/Challenges/`);
* the results in `docs/ledger.csv`: theorems, proved, queued, definitions, notes, in the book, and
  the reviews approved, stale and pending;
* the tasks in `tasks/*.toml`, by status;
* the commits that day, sorted into landings, audit records, features, fixes and the rest;
* the merges into `main` that day (first-parent merge commits), landings and other merges;
* the audits recorded that day, from the `reviews/*.json` files in `main`'s current tree, by the
  date each record carries (not the commit's), split by system, passes and objections apart;
* the worktrees and branches, which Git history can't tell: `sample` records them on each refresh
  in `~/WorkLocal/lean4mfg/dashboard/samples.jsonl`, at most once an hour, and each day shows the
  day's largest sample. The series starts on the day sampling began.

It reads Git objects only: no checkout, no build. A blob's line count and a day's figures are cached
under `~/WorkLocal/lean4mfg/dashboard-cache/`, so only new days, and today, are measured again.
Standard library only.
"""

from __future__ import annotations

import csv
import io
import json
import re
import subprocess
import threading
from datetime import datetime, timezone
from pathlib import Path

CACHE = Path.home() / "WorkLocal" / "lean4mfg" / "dashboard-cache"
SAMPLES = Path.home() / "WorkLocal" / "lean4mfg" / "dashboard" / "samples.jsonl"
SYSTEMS = ("codex", "antigravity", "claude")
SAMPLE_KEYS = ("worktrees", "branches", "unmerged_branches")
VERSION = 2  # Bump when what a day records changes, so cached days are measured again.
LIBRARIES = ("AnalysisBase", "PDEBase", "NumericsBase", "MFG")


GENERATED_START = "<!-- generated:start -->"  # As project.GENERATED_START.
GENERATED_END = "<!-- generated:end -->"


def written_proof(text: str) -> bool:
    """As `proofs.written`, which the tests compare with this copy, for a page with no
    `.proof.json` beside it: whether a proof page is a written proof, and not a proof record."""
    lines = text.splitlines()
    body = text
    if lines and lines[0] == "---" and "---" in lines[1:]:
        end = lines.index("---", 1)
        if any(re.match(r"authored_by\s*:", line) for line in lines[1:end]):
            return True
        body = "\n".join(lines[end + 1:])
    if GENERATED_START in body:
        before, _, rest = body.partition(GENERATED_START)
        body = before + rest.partition(GENERATED_END)[2]
    return bool(body.strip())


class Blobs:
    """Line counts of Git blobs, through one `git cat-file --batch`, cached by blob id."""

    def __init__(self, root: Path, cache: dict[str, int]):
        self.cache = cache
        self.proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=root,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def read(self, sha: str) -> bytes:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(sha.encode() + b"\n")
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if len(header) < 3 or header[1] == b"missing":
            return b""
        data = self.proc.stdout.read(int(header[2]))
        self.proc.stdout.read(1)  # the newline after the object
        return data

    def lines(self, sha: str) -> int:
        if sha not in self.cache:
            data = self.read(sha)
            self.cache[sha] = data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0)
        return self.cache[sha]

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait()
        if self.proc.stdout:
            self.proc.stdout.close()


def git(root: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True).stdout


def bucket(path: str) -> str | None:
    """Which series a Lean file counts toward, or None."""
    if not path.endswith(".lean") or "/.lake/" in path or path.startswith("vendor/"):
        return None
    parts = path.split("/")
    if parts[0] == "lean" and len(parts) > 2:
        return parts[1] if parts[1] in LIBRARIES else "Papers" if parts[1] == "Papers" else None
    if parts[0] == "Challenges":
        return "Challenges"
    if parts[0] == "examples" and len(parts) > 3:
        return {"lean": "Papers", "Challenges": "Challenges"}.get(parts[2])
    return None


def ledger_figures(text: str) -> dict:
    rows = list(csv.DictReader(io.StringIO(text))) if text else []
    theorems = [r for r in rows if r.get("type") == "theorem"]

    def proved(r: dict) -> bool:
        return (r.get("check_result") == "pass" or r.get("formal_evidence") == "proof checked"
                or (r.get("label") or "").startswith("Proved"))
    reviews = {k: sum(1 for r in rows if r.get("review") == k) for k in ("approved", "stale", "pending")}
    return {
        "notes": len(rows),
        "theorems": len(theorems),
        "proved": sum(1 for r in theorems if proved(r)),
        "definitions": sum(1 for r in rows if r.get("type") == "definition"),
        "in_book": sum(1 for r in rows if r.get("in_book_of_results") == "yes"),
        "theorems_in_book": sum(1 for r in theorems if r.get("in_book_of_results") == "yes"),
        "proved_in_book": sum(1 for r in theorems if r.get("in_book_of_results") == "yes" and proved(r)),
        "definitions_in_book": sum(1 for r in rows if r.get("type") == "definition"
                                   and r.get("in_book_of_results") == "yes"),
        **reviews,
    }


STATUS = re.compile(rb'^status\s*=\s*"([^"]*)"', re.M)


def kind_of(subject: str) -> str:
    """A commit's kind, for the activity chart."""
    if subject.startswith("chore(land)"):
        return "landings"
    if subject.startswith("chore(reviews)") or subject.startswith("chore(audit"):
        return "audits"
    if subject.startswith("feat"):
        return "features"
    if subject.startswith("fix"):
        return "fixes"
    return "other"


def merge_kind(subject: str) -> str:
    """A merge commit on `main`: a landing by `mfg.py land`, or another merge."""
    return "landings" if subject.startswith("chore(land)") else "other"


def local_day(stamp: str) -> str | None:
    """The local calendar day of an ISO time, or None if it doesn't parse."""
    try:
        when = datetime.fromisoformat(stamp.replace("Z", "+00:00"))
    except (TypeError, ValueError):
        return None
    return (when.astimezone() if when.tzinfo else when).strftime("%Y-%m-%d")


def audit_counts(records: list[dict]) -> dict[str, dict]:
    """Audit records per day, by system: `agent` is a passing audit, `objection` a failing one.
    A person's approval (`human`) and `reaudit` requests aren't audits, and aren't counted."""
    days: dict[str, dict] = {}
    for r in records:
        if not isinstance(r, dict):
            continue
        kind = {"agent": "audits", "objection": "objections"}.get(r.get("kind"))
        day = local_day(r.get("date", "")) if kind else None
        if not day:
            continue
        system = r.get("system") if r.get("system") in SYSTEMS else "other"
        d = days.setdefault(day, {"audits": {}, "objections": {}})
        d[kind][system] = d[kind].get(system, 0) + 1
    return days


def review_records(root: Path, ref: str, blobs: "Blobs") -> list[dict]:
    """Every record in `reviews/*.json` at `ref`, read from Git objects."""
    out: list[dict] = []
    for line in git(root, "ls-tree", ref, "reviews/").splitlines():
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) < 3 or parts[1] != "blob" or not path.endswith(".json"):
            continue
        try:
            data = json.loads(blobs.read(parts[2]))
        except ValueError:
            continue
        out += [r for r in (data if isinstance(data, list) else [data]) if isinstance(r, dict)]
    return out


def take_sample(root: Path) -> dict:
    """How many worktrees (besides the main checkout), local branches (besides `main`) and
    branches with commits `main` lacks there are now."""
    trees = [l for l in git(root, "worktree", "list", "--porcelain").splitlines()
             if l.startswith("worktree ")]
    names = [b for b in git(root, "for-each-ref", "--format=%(refname:short)", "refs/heads").split()
             if b != "main"]
    unmerged = [b for b in git(root, "for-each-ref", "--no-merged=main", "--format=%(refname:short)",
                                "refs/heads").split() if b != "main"]
    return {"worktrees": max(0, len(trees) - 1), "branches": len(names),
            "unmerged_branches": len(unmerged)}


def record_sample(path: Path, sample: dict, now: datetime) -> bool:
    """Append `sample` at `now` to `path`, unless a sample was already taken this hour."""
    stamp = now.astimezone().isoformat(timespec="seconds")
    try:
        last = path.read_text().strip().splitlines()[-1:]
        if last and json.loads(last[0]).get("time", "")[:13] == stamp[:13]:
            return False
    except (OSError, ValueError):
        pass
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a") as fh:
        fh.write(json.dumps({"time": stamp, **sample}) + "\n")
    return True


def daily_samples(path: Path) -> dict[str, dict]:
    """Each day's largest value of each sampled count."""
    days: dict[str, dict] = {}
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return days
    for line in lines:
        try:
            s = json.loads(line)
        except ValueError:
            continue
        day = local_day(s.get("time", "")) if isinstance(s, dict) else None
        if not day:
            continue
        d = days.setdefault(day, {})
        for k in SAMPLE_KEYS:
            if isinstance(s.get(k), int):
                d[k] = max(d.get(k, 0), s[k])
    return days


def measure(root: Path, sha: str, blobs: Blobs) -> dict:
    lean = {k: 0 for k in (*LIBRARIES, "Papers", "Challenges")}
    files = 0
    pages: dict[str, str] = {}
    beside: set[str] = set()
    tasks: dict[str, int] = {}
    for line in git(root, "ls-tree", "-r", sha, "--", "lean", "Challenges", "examples", "tasks",
                    "vault/_proofs").splitlines():
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) < 3 or parts[1] != "blob":
            continue
        if path.startswith("vault/_proofs/"):
            if path.endswith(".proof.md"):
                pages[path] = parts[2]
            elif path.endswith(".proof.json"):
                beside.add(path.removesuffix(".json") + ".md")
            continue
        if path.startswith("tasks/") and path.endswith(".toml") and "_template" not in path:
            m = STATUS.search(blobs.read(parts[2])[:4000])
            status = m.group(1).decode() if m else "unknown"
            tasks[status] = tasks.get(status, 0) + 1
            continue
        b = bucket(path)
        if b:
            lean[b] += blobs.lines(parts[2])
            files += 1
    # The written proofs, the book of proofs' entries, and not the proof records the tools write.
    proofs = sum(1 for path, blob in pages.items()
                 if path in beside or written_proof(blobs.read(blob).decode("utf-8", "replace")))
    ledger = git(root, "show", f"{sha}:docs/ledger.csv")
    return {"lean": lean, "lean_files": files, "ledger": ledger_figures(ledger), "tasks": tasks,
            "written_proofs": proofs}


def compute(root: Path) -> dict:
    """Every day's figures, measuring only days not already cached (and always today)."""
    CACHE.mkdir(parents=True, exist_ok=True)
    blob_file, day_file = CACHE / "blob-lines.json", CACHE / "days.json"
    try:
        blob_cache = json.loads(blob_file.read_text())
    except (OSError, ValueError):
        blob_cache = {}
    try:
        days_cache = json.loads(day_file.read_text())
        if days_cache.get("version") != VERSION:
            days_cache = {}
    except (OSError, ValueError):
        days_cache = {}
    cached = days_cache.get("days", {})

    commits = git(root, "log", "--first-parent", "--format=%H%x09%cI%x09%P%x09%s", "main").splitlines()
    by_day: dict[str, dict] = {}
    for line in reversed(commits):  # oldest first, so the last one seen each day wins
        sha, when, parents, subject = (line.split("\t", 3) + ["", "", ""])[:4]
        day = when[:10]
        d = by_day.setdefault(day, {"sha": sha, "commits": {}, "merges": {}})
        d["sha"] = sha
        k = kind_of(subject)
        d["commits"][k] = d["commits"].get(k, 0) + 1
        if len(parents.split()) > 1:
            m = merge_kind(subject)
            d["merges"][m] = d["merges"].get(m, 0) + 1

    today = datetime.now().astimezone().strftime("%Y-%m-%d")
    blobs = Blobs(root, blob_cache)
    out = []
    try:
        audits = audit_counts(review_records(root, "main", blobs))
        # An audit dated on a day with no commit on `main` counts on the next day that has one.
        known = sorted(by_day)
        for day in sorted(audits):
            later = [k for k in known if k >= day]
            if later and later[0] != day:
                into = audits.setdefault(later[0], {"audits": {}, "objections": {}})
                for kind, counts in audits.pop(day).items():
                    for system, n in counts.items():
                        into[kind][system] = into[kind].get(system, 0) + n
        samples = daily_samples(SAMPLES)
        for day in sorted(by_day):
            d = by_day[day]
            hit = cached.get(day)
            if hit and hit.get("sha") == d["sha"] and day != today:
                figures = hit
            else:
                figures = {"sha": d["sha"], **measure(root, d["sha"], blobs)}
            figures["commits"] = d["commits"]
            cached[day] = figures
            a = audits.get(day, {})
            out.append({"day": day, **figures, "merges": d["merges"], "audits": a.get("audits", {}),
                        "objections": a.get("objections", {}), "sample": samples.get(day)})
    finally:
        blobs.close()
    blob_file.write_text(json.dumps(blob_cache))
    day_file.write_text(json.dumps({"version": VERSION, "days": cached}))
    return {"days": out, "at": datetime.now(timezone.utc).isoformat(timespec="seconds")}


def to_csv(history: dict) -> str:
    """The history as CSV, one row per day, for the report's download."""
    buf = io.StringIO()
    w = csv.writer(buf)
    lean_keys = (*LIBRARIES, "Papers", "Challenges")
    ledger_keys = ("notes", "theorems", "proved", "definitions", "in_book", "theorems_in_book",
                   "proved_in_book", "definitions_in_book", "approved", "stale", "pending")
    task_keys = sorted({k for d in history.get("days", []) for k in d.get("tasks", {})})
    commit_keys = ("landings", "audits", "features", "fixes", "other")
    systems = (*SYSTEMS, "other")
    w.writerow(["day", "commit", "lean_lines_total", *[f"lean_{k}" for k in lean_keys], "lean_files",
                *ledger_keys, "queued", "written_proofs", *[f"tasks_{k}" for k in task_keys],
                *[f"commits_{k}" for k in commit_keys], "merges_landings", "merges_other",
                *[f"audits_{k}" for k in systems], *[f"objections_{k}" for k in systems],
                *SAMPLE_KEYS])
    for d in history.get("days", []):
        L, R = d["lean"], d["ledger"]
        w.writerow([d["day"], d["sha"][:8], sum(L.values()), *[L.get(k, 0) for k in lean_keys],
                    d["lean_files"], *[R.get(k, 0) for k in ledger_keys], R["theorems"] - R["proved"],
                d.get("written_proofs", 0),
                    *[d["tasks"].get(k, 0) for k in task_keys],
                    *[d["commits"].get(k, 0) for k in commit_keys],
                    *[d.get("merges", {}).get(k, 0) for k in ("landings", "other")],
                    *[d.get("audits", {}).get(k, 0) for k in systems],
                    *[d.get("objections", {}).get(k, 0) for k in systems],
                    *[(d.get("sample") or {}).get(k, "") for k in SAMPLE_KEYS]])
    return buf.getvalue()


class History:
    """Recomputes in a background thread; `get` returns the latest result at once."""

    def __init__(self, root: Path, every: float = 600):
        self.root, self.every = root, every
        self.data: dict | None = None
        self.error: str | None = None
        self.running = False
        self.wake = threading.Event()

    def loop(self) -> None:
        while True:
            self.running = True
            try:
                record_sample(SAMPLES, take_sample(self.root), datetime.now())
            except Exception:  # noqa: BLE001  A missed sample is only a gap in one chart.
                pass
            try:
                self.data, self.error = compute(self.root), None
            except Exception as exc:  # noqa: BLE001  Shown on the page; the next pass retries.
                self.error = f"{type(exc).__name__}: {exc}"
            self.running = False
            self.wake.wait(self.every)
            self.wake.clear()

    def start(self) -> None:
        threading.Thread(target=self.loop, daemon=True).start()
