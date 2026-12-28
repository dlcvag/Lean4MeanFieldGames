"""The durable work queue, level C of section 12 of plan.md. Standard library only.

`mfg.py queue add|show|cancel|retry` edit and read it, and `mfg.py run` is its one scheduler. The
queue schedules the existing commands: each job is a short list of steps, and each step is an
`mfg.py` command (`dispatch-audit`, `audit-collect`, `land`, `delegate`, `dispatch`,
`commit-worker`), a wait for a Codex run to end, or the merge of `refresh-branch` below. Nothing
here re-implements what those commands do or check.

**State.** `~/WorkLocal/lean4mfg/queue/state.json` holds the jobs, and `queue/events.jsonl` is an
append-only log of every transition. Both are machine state, outside the repository, like the build
lock. `MFG_QUEUE_DIR` names another folder, for tests. Every change to the state happens under a
`flock` on `queue/state.lock`, and the file is replaced atomically, so a reader never sees half of
it.

**Restarts.** A step's command runs under a small wrapper (`workqueue.py _exec`), in its own
session, so it outlives the scheduler. The scheduler takes a `flock` on the step's lock file and
hands the descriptor to the wrapper, which passes it to the command: the lock is held for as long
as either lives, and the kernel releases it when both are gone, however they end. The wrapper
writes the command's exit status to the step's exit file before it ends. So on any later look,
including the first after a restart, a step is in one of three states, with no race: an exit file
(finished), the lock held (still running), or neither (lost, which fails the job). A Codex run is
watched through its process number in `logs/dispatch.log`, as `dispatch` and `audit-collect` do.
An audit job keeps the name of its own run (`AUDIT-<name>.log`), and collects that run by name.

**Limits.** A job starts only when the jobs it waits on are done, and then each step only when:
- for a Codex job (`codex-audit`, `dispatch`): no Codex run started outside the queue is live, and
  the budget in `budget.toml` allows a run. A `dispatch` job shares the queue with no other Codex
  job. Up to `AUDIT_PLACES` `codex-audit` jobs run together, never two on one note, and one at a
  time starts its run, so that each run is on record, and counted in the budget, before the next
  job looks. A job keeps its Codex place until its last step. A job's steps run with the
  `tools/mfg.py` of its own folder, and a folder that hasn't merged `main` may have tools from
  before runs had names: its `audit-collect` takes no `--run` and collects the latest run, so
  such an audit job shares the queue with no other Codex job, as every audit job once did;
- for a step that commits on `main` (`land`, `delegate`, `dispatch`, `audit-collect`): no other such
  step of the queue runs on that checkout, and no landing holds the build slot there;
- for `land`: no other landing runs or waits on the machine. It starts even while the build slot is
  held, and waits at the front of the slot's line (`buildlock`);
- for a step on a branch (`land --branch`, `refresh-branch`): no other step on that branch runs.

**`external-audit`** is a job for an auditor a person drives, such as Antigravity, which has no
command line here: the scheduler never runs it. `mfg.py audit-next <system>` offers its notes, one
at a time, in the job's folder, and marks it done once that folder's `reviews/<note>.json` holds an
audit or objection by the system for every note, made after the job was queued. So a `land` queued
`--after` it waits for those audits, as it would for a `codex-audit` job.

**`refresh-branch`** merges `main` into a branch in its worktree. It resolves the conflicts the
proposal calls record-only, and stops on anything else, aborting the merge:
- `reviews/*.json` and comparison files take `main`'s version;
- a note takes `main`'s generated section, and its body if only one side changed the body;
- `docs/ledger.csv` takes `main`'s version;
- `docs/SPEC_CHANGES.md` keeps both sides' entries.
Generated sections and the ledger are written again by the gates when the branch lands (`check`
runs `refresh`), so the merge doesn't build Lean to regenerate them.
"""
from __future__ import annotations

import contextlib
import fcntl
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path

DIR_VARIABLE = "MFG_QUEUE_DIR"
KINDS = ("codex-audit", "land", "refresh-branch", "delegate", "dispatch", "external-audit",
         "full-replay")
CODEX_KINDS = ("codex-audit", "dispatch")
# Done by an auditor a person drives, through `mfg.py audit-next`, and never by the scheduler.
EXTERNAL_KINDS = ("external-audit",)
AUDIT_PLACES = 2  # How many Codex audit runs may be live at once, in the queue or outside it.
# In a `tools/mfg.py` whose `dispatch-audit` names its run and whose `audit-collect` takes `--run`.
NAMED_RUNS_MARKER = "NAMED_AUDIT_RUNS"
FINISHED = ("done", "failed", "cancelled")
POLL_SECONDS = 15.0
HERE = Path(__file__).resolve()
# A step that exits with this was refused for a reason that passes by itself, such as files not yet
# committed on main or a full disk: the job waits and tries again, a few times, and doesn't fail.
TRANSIENT_EXIT = 75
TRANSIENT_TRIES = 3
TRANSIENT_DELAY_SECONDS = 300.0
# The scheduler ends with this when its own code has changed on disk, and `mfg.py run` starts it again.
RELOAD_EXIT = 64
HOUSEKEEPING_SECONDS = 600.0
# A job's place in line: the scheduler looks at lower numbers first, and at jobs of one number in
# the order they were added. `mfg.py queue add` gives the release's scope the first of these.
PRIORITY = 100
SCOPE_PRIORITY = 50
CODEX_PROCESS = re.compile(r"(^|/)codex (exec|e) ")
GENERATED_START = "<!-- generated:start -->"  # As project.GENERATED_START.
GENERATED_END = "<!-- generated:end -->"  # As project.GENERATED_END.
COMPARISON = re.compile(r"reviews/.+\.comparison(\.[^/]+)?\.md")


def queue_dir() -> Path:
    named = os.environ.get(DIR_VARIABLE)
    return Path(named) if named else Path.home() / "WorkLocal" / "lean4mfg" / "queue"


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


@dataclass
class Machine:
    """What the scheduler asks of the machine and of `mfg.py`. `mfg.py` passes its own functions,
    and tests pass fakes."""
    mfg_argv: Callable[[Path], list[str]]  # The command that runs `mfg.py` of a checkout.
    dispatches: Callable[[], list[dict]]  # The entries of `logs/dispatch.log`.
    is_alive: Callable[[int], bool]
    budget_refusal: Callable[[], str]  # Why the Codex budget allows no run, or "".
    slot_holder: Callable[[], dict | None]  # buildlock.holder
    landing: Callable[[Path], dict | None]  # buildlock.landing_of
    # Command lines of live `codex exec` processes, but for those of the runs with these process
    # numbers, which are the queue's own.
    codex_processes: Callable[[set[int]], list[str]]
    # Whether a live process is a Codex run, so that a process number the system has since given
    # to another process isn't taken for an old run. Tests leave the default.
    is_codex: Callable[[int], bool] = lambda pid: True
    # Whether a landing outside the queue is running or waiting (`landing.lock`), since only one
    # may run or wait at a time and a second `land` refuses. Tests leave the default.
    landing_waiting: Callable[[], bool] = lambda: False
    # Whether a branch brings audit records of its own (`brings_audits`): such a branch lands alone.
    carries_audits: Callable[[Path, str], bool] = lambda folder, branch: brings_audits(folder, branch)
    # Called now and then by a running scheduler, for work that keeps itself going, such as
    # queueing the nightly full replay. It must not raise.
    housekeeping: Callable[[], None] = lambda: None
    # Whether a folder's own `tools/mfg.py` names audit runs (`names_audit_runs`).
    named_runs: Callable[[Path], bool] = lambda folder: True


def codex_processes(own: set[int] | frozenset[int] = frozenset()) -> list[str]:
    """Live `codex exec` processes, from `ps`, whoever started them, but for those of the runs with
    the process numbers `own`. A run is started in its own session, so a process belongs to it if
    it is in the run's process group, or descends from the run's process."""
    try:
        out = subprocess.run(["ps", "-ww", "-axo", "pid=,ppid=,pgid=,command="],
                             capture_output=True, text=True, timeout=20).stdout
    except (OSError, subprocess.SubprocessError):
        return []
    return outside_codex(out, own)


def outside_codex(listing: str, own: set[int] | frozenset[int]) -> list[str]:
    """The `codex exec` command lines of a `ps` listing (`pid ppid pgid command`) outside `own`."""
    rows = []
    for line in listing.splitlines():
        fields = line.split(None, 3)
        if len(fields) == 4 and all(f.isdigit() for f in fields[:3]):
            rows.append((int(fields[0]), int(fields[1]), int(fields[2]), fields[3].strip()))
    parent = {pid: ppid for pid, ppid, _, _ in rows}

    def ours(pid: int, group: int) -> bool:
        seen = set()
        while pid in parent and pid not in seen and pid not in own:
            seen.add(pid)
            pid = parent[pid]
        return group in own or pid in own
    return [command for pid, _, group, command in rows
            if CODEX_PROCESS.search(command) and not ours(pid, group)]


def names_audit_runs(folder: Path) -> bool:
    """Whether the `tools/mfg.py` of a folder, which runs the steps of the folder's jobs, names its
    audit runs and collects one by name. A worktree that hasn't merged `main` may not."""
    try:
        return NAMED_RUNS_MARKER in (folder / "tools" / "mfg.py").read_text(encoding="utf-8")
    except OSError:
        return False


def audit_run_name(entry: dict) -> str:
    """The name of an audit run in `logs/dispatch.log`: the stamp of its `AUDIT-<stamp>.log`."""
    log = Path(entry.get("log", "")).name
    return entry.get("run") or log.removeprefix("AUDIT-").removesuffix(".log")


# The state ---------------------------------------------------------------------------------------

def _empty() -> dict:
    return {"version": 1, "next": 1, "jobs": []}


def read_state(folder: Path | None = None) -> dict:
    """The state, without the lock: the file is only ever replaced whole."""
    path = (folder or queue_dir()) / "state.json"
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return _empty()


def _write_state(folder: Path, data: dict) -> None:
    path = folder / "state.json"
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
    os.replace(temporary, path)


@contextlib.contextmanager
def locked(folder: Path | None = None):
    """The state, for changing: the lock is held for the body, and the state written after it."""
    folder = folder or queue_dir()
    folder.mkdir(parents=True, exist_ok=True)
    fd = os.open(folder / "state.lock", os.O_RDWR | os.O_CREAT, 0o644)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        data = read_state(folder)
        yield data
        _write_state(folder, data)
    finally:
        os.close(fd)


def log_event(job: dict | None, event: str, qdir: Path | None = None, **details) -> None:
    folder = qdir or queue_dir()
    folder.mkdir(parents=True, exist_ok=True)
    entry = {"time": now(), "job": job["id"] if job else None, "event": event, **details}
    if job:
        entry["state"] = job["state"]
    with open(folder / "events.jsonl", "a", encoding="utf-8") as out:
        out.write(json.dumps(entry) + "\n")


def events(folder: Path | None = None) -> list[dict]:
    path = (folder or queue_dir()) / "events.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def find(data: dict, job_id: str) -> dict | None:
    return next((job for job in data["jobs"] if job["id"] == job_id), None)


# Jobs and their steps ----------------------------------------------------------------------------

def steps_of(job: dict) -> list[dict]:
    """The job's steps: `name`, `wait` (a Codex run, with no command), and `needs`, the places the
    step takes while its command runs."""
    kind, args = job["kind"], job["args"]
    branches = {f"branch:{b}" for b in args.get("branches", [])}
    if kind == "codex-audit":
        return [{"name": "dispatch-audit", "needs": set()},
                {"name": "codex", "wait": True, "needs": set()},
                {"name": "audit-collect", "needs": {"main"}}]
    if kind == "dispatch":
        steps = [{"name": "dispatch", "needs": {"main"}},
                 {"name": "codex", "wait": True, "needs": set()}]
        if args.get("commit_worker"):
            steps.append({"name": "commit-worker", "needs": set()})
        return steps
    if kind == "delegate":
        return [{"name": "delegate", "needs": {"main"}}]
    if kind == "land":
        return [{"name": "land", "needs": {"main", "slot", *branches}}]
    if kind == "refresh-branch":
        return [{"name": "refresh-branch", "needs": {f"branch:{args['branch']}"}}]
    if kind == "full-replay":
        return [{"name": "full-replay", "needs": set()}]  # It takes the build slot itself.
    if kind == "external-audit":
        if not args.get("notes") or not args.get("system") or not args.get("branch"):
            raise ValueError("external-audit needs notes, a system and a branch")
        return [{"name": "external-audit", "external": True, "needs": set()}]
    raise ValueError(f"unknown kind {kind}")


def command_of(job: dict, step: str, machine: Machine) -> list[str]:
    args, folder = job["args"], Path(job["folder"])
    settings = []
    for name in ("model", "effort"):
        if job.get(name):
            settings += [f"--{name}", job[name]]
    mfg = machine.mfg_argv(folder)
    if step == "dispatch-audit":
        return [*mfg, "dispatch-audit", *args["notes"], *settings,
                *(["--second-opinion"] if args.get("second_opinion") else [])]
    if step == "audit-collect":
        # Its own run, by name. A job started before runs had names collects the latest run.
        named = (job.get("codex") or {}).get("run")
        return [*mfg, "audit-collect", *(["--run", named] if named else [])]
    if step == "dispatch":
        return [*mfg, "dispatch", args["task"], *settings]
    if step == "commit-worker":
        return [*mfg, "commit-worker", args["task"]]
    if step == "delegate":
        return [*mfg, "delegate", args["task"]]
    if step == "land":
        if args.get("branches"):
            branches = [*args["branches"], *job.get("batch_branches", [])]
            return [*mfg, "land", *[x for b in branches for x in ("--branch", b)]]
        return [*mfg, "land", *args["tasks"]]
    if step == "refresh-branch":
        return [sys.executable, str(HERE), "refresh-branch", "--branch", args["branch"]]
    if step == "full-replay":
        return [*mfg, "full-replay"]
    raise ValueError(f"unknown step {step}")  # An external-audit job runs no command.


def describe_args(job: dict) -> str:
    args = job["args"]
    if job["kind"] == "codex-audit":
        text = " ".join(args["notes"]) + (" (second opinion)" if args.get("second_opinion") else "")
    elif job["kind"] == "land":
        text = " ".join(args.get("tasks") or [f"--branch {b}" for b in args.get("branches", [])])
    elif job["kind"] == "refresh-branch":
        text = args["branch"]
    elif job["kind"] == "full-replay":
        text = "of main, ignoring the replay cache"
    elif job["kind"] in EXTERNAL_KINDS:
        text = f"{' '.join(args['notes'])}, by {args['system']}, on {args['branch']}"
    else:
        text = args["task"] + (" then commit-worker" if args.get("commit_worker") else "")
    for name in ("model", "effort"):
        if job.get(name):
            text += f", {name} {job[name]}"
    return text


def add(kind: str, args: dict, folder: Path, after: list[str] | None = None,
        model: str | None = None, effort: str | None = None, qdir: Path | None = None,
        priority: int | None = None) -> dict:
    """Queue a job. It runs once every job in `after` is done, and before the jobs of a higher
    `priority` number that could start at the same time."""
    if kind not in KINDS:
        raise ValueError(f"unknown kind {kind!r}: one of {', '.join(KINDS)}")
    with locked(qdir) as data:
        missing = [a for a in after or [] if not find(data, a)]
        if missing:
            raise ValueError(f"no jobs named {missing}")
        job = {"id": f"q{data['next']}", "kind": kind, "args": args, "folder": str(folder),
               "after": list(after or []), "model": model or "", "effort": effort or "",
               "state": "waiting", "step": 0, "attempts": 0, "created": now(), "started": "",
               "finished": "", "reason": "", "waiting_for": "", "proc": None, "codex": None,
               "history": [], "priority": PRIORITY if priority is None else int(priority)}
        steps_of(job)  # Refuses a malformed job now, not in the scheduler.
        data["next"] += 1
        data["jobs"].append(job)
        log_event(job, "added", qdir, kind=kind, args=args, folder=str(folder), after=job["after"])
    return job


def _kill_group(pid: int) -> None:
    with contextlib.suppress(ProcessLookupError, PermissionError):
        os.killpg(pid, signal.SIGTERM)


def lock_held(path: str | Path) -> bool:
    """Whether a step's lock is held, so its command still runs, found by trying to take it."""
    try:
        fd = os.open(path, os.O_RDWR)
    except OSError:
        return False
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    finally:
        os.close(fd)
    return False


def brings_audits(folder: Path, branch: str, base: str = "main") -> bool:
    """Whether a branch changes any review record since it left `base`. Its audits were made of
    the branch as it is, so it mustn't land in one trial merge with other branches: if one of them
    changes a file its notes depend on, the audits no longer match the tree that would land. The
    first automatic batch, of five branches on 4 December 2026, was refused for that after half
    an hour of building. If it can't be told, the answer is yes, and the branch lands alone."""
    try:
        found = subprocess.run(["git", "diff", "--name-only", f"{base}...{branch}", "--", "reviews"],
                               cwd=folder, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.SubprocessError):
        return True
    return found.returncode != 0 or bool(found.stdout.strip())


def last_line(log: str | Path, limit: int = 160) -> str:
    """The last line of a step's log that says something, for the reason a failed job shows."""
    try:
        with open(log, "rb") as handle:
            handle.seek(max(0, os.path.getsize(log) - 4000))
            lines = handle.read().decode("utf-8", "replace").splitlines()
    except OSError:
        return ""
    def short(text: str) -> str:
        return text if len(text) <= limit else text[:limit - 1] + "…"

    said = [line.strip().lstrip("- ").strip() for line in lines]
    # A refusal or a failure says why; the lines after it are often timings or advice.
    for text in said:
        if text.startswith(("Refused", "FAIL", "refused")) or ": refused:" in text:
            index = said.index(text)
            follow = next((t for t in said[index + 1:index + 3] if t), "")
            return short(text if not text.endswith(":") else f"{text} {follow}")
    for text in reversed(said):
        if text and not text.startswith(("Waiting for", "total ", "Phase times")):
            return short(text)
    return ""


def tools_snapshot() -> dict[str, int]:
    """When each of the tools' Python files last changed."""
    return {str(p): p.stat().st_mtime_ns for p in sorted(HERE.parent.glob("*.py"))}


def is_codex_process(pid: int) -> bool:
    """Whether this live process is a Codex run: its command line names `codex`."""
    return "codex" in process_command(pid)


def objections_recorded(job: dict, log: str) -> bool:
    """Whether `audit-collect` recorded every note of the job, at least one as an objection: its log
    has a `recorded audit.` or `recorded objection.` line for each note, and no other outcome."""
    try:
        text = Path(log).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    notes = job["args"].get("notes", [])
    outcome = {}
    for line in text.splitlines():
        for note in notes:
            if line.startswith(f"{note}: "):
                outcome[note] = line[len(note) + 2:].strip()
    return (bool(notes) and set(outcome) == set(notes)
            and all(v in ("recorded audit.", "recorded objection.") for v in outcome.values())
            and "recorded objection." in outcome.values())


def process_command(pid: int) -> str:
    """A live process's command line, or an empty string."""
    try:
        return subprocess.run(["ps", "-ww", "-o", "command=", "-p", str(pid)], capture_output=True,
                              text=True, timeout=20).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def cancel(job_id: str, qdir: Path | None = None) -> str:
    """Cancel a job. A running step's command is stopped, and so is the Codex run a running job
    started. A failed job is dismissed: it becomes cancelled, keeping why it failed, so that it
    no longer asks for a person's attention (until 4 December 2026 this refused, though the list
    of what needs attention named it as the way to dismiss one). Returns what was done."""
    with locked(qdir) as data:
        job = find(data, job_id)
        if not job:
            raise ValueError(f"no job named {job_id}")
        if job["state"] == "failed":
            job["reason"] = f"dismissed by `queue cancel`, after it failed: {job['reason']}"[:400]
            job["state"] = "cancelled"
            log_event(job, "cancelled", qdir, stopped=[], dismissed=True)
            return f"Dismissed {job_id}, which had failed."
        if job["state"] in FINISHED:
            raise ValueError(f"{job_id} is already {job['state']}")
        stopped = []
        proc = job.get("proc")
        if proc and lock_held(proc["lock"]):
            _kill_group(proc["pid"])
            stopped.append(f"its {proc['step']} command (process {proc['pid']})")
        run = job.get("codex")
        waiting = job["state"] == "running" and steps_of(job)[job["step"]].get("wait")
        # A process number can be reused, so only a process that is still Codex is stopped.
        if run and waiting and CODEX_PROCESS.search(process_command(run["pid"])):
            _kill_group(run["pid"])
            stopped.append(f"its Codex run (process {run['pid']})")
        job["state"], job["finished"], job["proc"] = "cancelled", now(), None
        job["reason"] = "cancelled by `queue cancel`"
        log_event(job, "cancelled", qdir, stopped=stopped)
    return f"Cancelled {job_id}" + (f", stopping {' and '.join(stopped)}." if stopped else ".")


def prioritize(job_id: str, priority: int, qdir: Path | None = None) -> str:
    """Give a job that hasn't finished a new place in line."""
    with locked(qdir) as data:
        job = find(data, job_id)
        if not job:
            raise ValueError(f"no job named {job_id}")
        if job["state"] in FINISHED:
            raise ValueError(f"{job_id} is {job['state']}, so its place in line no longer matters")
        before = job.get("priority", PRIORITY)
        job["priority"] = int(priority)
        log_event(job, "prioritized", qdir, before=before, priority=int(priority))
    return f"{job_id} now has priority {int(priority)} (it had {before}): lower numbers go first."


def set_after(job_id: str, after: list[str], qdir: Path | None = None) -> str:
    """Change which jobs a waiting job waits for. Before this a job queued behind the wrong one
    had to be cancelled and queued again. A job can't wait for itself, for a job that isn't
    there, or for one that waits for it."""
    with locked(qdir) as data:
        job = find(data, job_id)
        if not job:
            raise ValueError(f"no job named {job_id}")
        if job["state"] != "waiting":
            raise ValueError(f"{job_id} is {job['state']}, and only a waiting job's order is changed")
        after = list(dict.fromkeys(after))
        missing = [name for name in after if not find(data, name)]
        if missing:
            raise ValueError(f"no jobs named {missing}")

        def reaches(start: str, seen: set[str]) -> bool:
            if start == job_id:
                return True
            if start in seen:
                return False
            seen.add(start)
            return any(reaches(name, seen) for name in (find(data, start) or {}).get("after", []))
        circular = [name for name in after if reaches(name, set())]
        if circular:
            raise ValueError(f"{', '.join(circular)} waits for {job_id}, so {job_id} can't wait for it")
        before, job["after"] = job["after"], after
        job["waiting_for"] = ""
        log_event(job, "reordered", qdir, before=before, after=after)
    return (f"{job_id} now waits for {', '.join(after) if after else 'nothing'} "
            f"(it waited for {', '.join(before) if before else 'nothing'}).")


def set_fingerprints(job_id: str, fingerprints: dict[str, str], qdir: Path | None = None) -> str:
    """Record the versions of its notes an external-audit job is for (`recorded_by`)."""
    with locked(qdir) as data:
        job = find(data, job_id)
        if not job or job["kind"] not in EXTERNAL_KINDS:
            raise ValueError(f"{job_id} isn't an external-audit job")
        job["args"]["fingerprints"] = dict(fingerprints)
        log_event(job, "fingerprints", qdir, fingerprints=dict(fingerprints))
    return f"{job_id} now counts an audit of these versions, whenever it was made: {external_status(job)}."


def in_order(jobs: list[dict]) -> list[dict]:
    """The jobs as the scheduler looks at them: by priority, then in the order they were added."""
    return sorted(jobs, key=lambda job: job.get("priority", PRIORITY))  # A stable sort.


def retry(job_id: str, qdir: Path | None = None) -> str:
    """Put a failed or cancelled job back in the queue, at the step where it stopped."""
    with locked(qdir) as data:
        job = find(data, job_id)
        if not job:
            raise ValueError(f"no job named {job_id}")
        if job["state"] not in ("failed", "cancelled"):
            raise ValueError(f"{job_id} is {job['state']}, and only a failed or cancelled job is retried")
        step = steps_of(job)[job["step"]]["name"] if job["step"] < len(steps_of(job)) else "?"
        if step == "codex":  # The run is over or gone: what's left is to collect it, or nothing.
            job["step"] += 1
        job.update(state="waiting", finished="", reason="", waiting_for="", proc=None,
                   transient=0, not_before="", batched_into="")
        log_event(job, "retried", qdir, step=job["step"])
    return f"{job_id} waits again, from its step {job['step'] + 1}."


# External audits ---------------------------------------------------------------------------------

def _moment(text: object) -> datetime | None:
    try:
        moment = datetime.fromisoformat(str(text))
    except ValueError:
        return None
    return moment if moment.tzinfo else moment.replace(tzinfo=timezone.utc)


def note_changed_since(folder: Path, note: str, commit: str) -> bool:
    """Whether the note's file in `folder` differs from its text at `commit`. A fingerprint covers
    the Statement and the Lean, not the rest of the note, so a fix to a note's Fidelity section,
    say, leaves it unchanged. False when there is no commit, no such note, or the commit doesn't
    have the file (the note may have moved), so that an objection is then taken to stand."""
    if not commit:
        return False
    folder = Path(folder)
    paths = [p for p in sorted((folder / "vault").rglob(f"{note}.md"))
             if not p.relative_to(folder / "vault").parts[0].startswith("_")]
    if not paths:
        return False
    try:
        old = subprocess.run(["git", "-C", str(folder), "show",
                              f"{commit}:{paths[0].relative_to(folder).as_posix()}"],
                             capture_output=True, timeout=30)
        return old.returncode == 0 and old.stdout != paths[0].read_bytes()
    except (OSError, subprocess.SubprocessError):
        return False


def outdated_objection(folder: Path, note: str, entry: dict) -> bool:
    """Whether `entry` is an objection whose note has changed since the commit it reviewed. Such an
    objection is no longer its family's answer to the note: the change may be its fix. On 15
    December 2026 Antigravity objected to four notes' Fidelity sections, the fix of 16 December
    left their fingerprints as they were, and `audit-next` never offered the notes again."""
    return (entry.get("kind") == "objection"
            and note_changed_since(folder, note, str(entry.get("reviewed_commit", ""))))


def objection_answered(folder: Path, note: str, family: str, fingerprint: str) -> bool:
    """Whether `family`'s latest objection to this version of the note is outdated
    (`outdated_objection`), so that the family should be asked to audit the note again."""
    try:
        entries = json.loads((Path(folder) / "reviews" / f"{note}.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    mine = [e for e in entries if isinstance(e, dict) and e.get("family") == family
            and e.get("fingerprint") == fingerprint and e.get("kind") == "objection"] \
        if isinstance(entries, list) else []
    return bool(mine) and outdated_objection(folder, note, mine[-1])


def recorded_by(folder: Path, note: str, system: str, since: str, fingerprint: str = "") -> bool:
    """Whether the folder's `reviews/<note>.json` has an audit or objection by `system` (a record of
    kind `agent` or `objection`, as `mfg.py audit` and `object` write them) dated `since` or later,
    or, when the job knows the `fingerprint` of the version it is for, one of that very version
    whenever it was made. Without the second rule an audit recorded a minute before its job was
    queued didn't count, and the auditor was asked for it again (4 December 2026). An objection
    whose note has changed since (`outdated_objection`) doesn't count. It reads the records and
    the note's history only, and never the folder's export."""
    try:
        entries = json.loads((Path(folder) / "reviews" / f"{note}.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    start = _moment(since)
    if start is None or not isinstance(entries, list):
        return False
    for entry in entries:
        if not isinstance(entry, dict) or entry.get("kind") not in ("agent", "objection"):
            continue
        when = _moment(entry.get("date", ""))
        if entry.get("system") != system or outdated_objection(folder, note, entry):
            continue
        if (when is not None and when >= start) or (fingerprint and entry.get("fingerprint") == fingerprint):
            return True
    return False


def external_recorded(job: dict) -> list[str]:
    """The notes of an external-audit job its system has recorded since the job was queued."""
    args = job["args"]
    known = args.get("fingerprints") or {}
    return [note for note in args["notes"]
            if recorded_by(Path(job["folder"]), note, args["system"], job["created"],
                           known.get(note, ""))]


def external_status(job: dict) -> str:
    return (f"waiting for {job['args']['system']}: {len(external_recorded(job))} of "
            f"{len(job['args']['notes'])} notes recorded")


def close_external(data: dict, qdir: Path | None = None) -> list[str]:
    """Mark done every live external-audit job whose `after` jobs are done and whose every note
    its system has recorded, and return their names. The scheduler does this at each step, and
    `audit-next` before it offers a note. Until 4 December 2026 only `audit-next` did, and it
    stopped at the first job with a note left, so a finished job behind an unfinished one stayed
    waiting, with the landing queued after it, until someone noticed."""
    closed = []
    for job in data["jobs"]:
        if job["kind"] not in EXTERNAL_KINDS or job["state"] not in ("waiting", "running"):
            continue
        if any((find(data, name) or {}).get("state") != "done" for name in job["after"]):
            continue
        recorded = external_recorded(job)
        if len(recorded) < len(job["args"]["notes"]):
            continue
        reason = f"{job['args'].get('system', '?')} recorded all {len(recorded)} notes"
        job.update(state="done", step=len(steps_of(job)), finished=now(), reason=reason,
                   waiting_for="", started=job["started"] or now())
        log_event(job, "done", qdir, reason=reason)
        closed.append(job["id"])
    return closed


def next_external(system: str, qdir: Path | None = None) -> tuple[dict, str, list[str]] | None:
    """The next note `system` should audit from the queue: in the first live external-audit job for
    it, by priority and then in the order added, whose `after` jobs are done, the first note it hasn't recorded. A job whose every note is
    recorded is marked done on the way, so that the jobs waiting on it can start, and the next job
    is looked at. Returns a copy of the job, the note and the notes already recorded, or None."""
    with locked(qdir) as data:
        close_external(data, qdir)
        for job in in_order(data["jobs"]):
            if (job["kind"] not in EXTERNAL_KINDS or job["args"].get("system") != system
                    or job["state"] not in ("waiting", "running")):
                continue
            if any((find(data, name) or {}).get("state") != "done" for name in job["after"]):
                continue
            recorded = external_recorded(job)
            left = [note for note in job["args"]["notes"] if note not in recorded]
            if not left:
                reason = f"{system} recorded all {len(recorded)} notes"
                job.update(state="done", step=len(steps_of(job)), finished=now(), reason=reason,
                           waiting_for="", started=job["started"] or now())
                log_event(job, "done", qdir, reason=reason)
                continue
            if job["state"] == "waiting":
                job.update(state="running", attempts=job["attempts"] + 1,
                           started=job["started"] or now())
                log_event(job, "running", qdir, attempt=job["attempts"])
            return json.loads(json.dumps(job)), left[0], recorded
    return None


# The scheduler -----------------------------------------------------------------------------------

class AlreadyRunning(RuntimeError):
    """Another scheduler holds the queue."""


def scheduler_holder(qdir: Path | None = None) -> dict | None:
    """The running scheduler's record, or None."""
    path = (qdir or queue_dir()) / "run.lock"
    if not lock_held(path):
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8") or "{}")
    except (OSError, ValueError):
        return {}


class Scheduler:
    """One scheduler for the machine. `step` looks at every job once, and starts what it may."""

    def __init__(self, machine: Machine, qdir: Path | None = None, say=print):
        self.machine = machine
        self.qdir = qdir or queue_dir()
        self.say = say
        self.children: list[subprocess.Popen] = []
        self.fd: int | None = None

    # The scheduler's own lock.
    def acquire(self) -> None:
        self.qdir.mkdir(parents=True, exist_ok=True)
        (self.qdir / "logs").mkdir(exist_ok=True)
        fd = os.open(self.qdir / "run.lock", os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            os.close(fd)
            raise AlreadyRunning(f"a scheduler is running: {scheduler_holder(self.qdir)}") from None
        os.ftruncate(fd, 0)
        os.pwrite(fd, json.dumps({"pid": os.getpid(), "since": now()}).encode(), 0)
        self.fd = fd

    def release(self) -> None:
        if self.fd is not None:
            os.ftruncate(self.fd, 0)
            os.close(self.fd)
            self.fd = None

    # Looking at running work.
    def inspect(self, job: dict) -> str:
        """What a running job's current step is doing: `running`, `finished`, `lost` or `idle`."""
        proc = job.get("proc")
        if proc:
            if Path(proc["exit"]).exists():
                return "finished"
            return "running" if lock_held(proc["lock"]) else "lost"
        if job.get("codex") and steps_of(job)[job["step"]].get("wait"):
            return "running" if self.machine.is_alive(job["codex"]["pid"]) else "finished"
        return "idle"

    def reconcile(self) -> list[str]:
        """On start: say what each job marked running is doing now. `step` then acts on it."""
        found = []
        data = read_state(self.qdir)
        for job in data["jobs"]:
            if job["state"] != "running" or job["kind"] in EXTERNAL_KINDS:
                continue
            status = self.inspect(job)
            step = steps_of(job)[job["step"]]["name"]
            line = {"running": f"{job['id']}: {step} still running",
                    "finished": f"{job['id']}: {step} finished while no scheduler ran",
                    "lost": f"{job['id']}: {step} ended with no exit status recorded, so it fails",
                    "idle": f"{job['id']}: waiting to start {step}"}[status]
            found.append(line)
            log_event(job, "reconciled", self.qdir, step=step, status=status)
        return found

    def _finish(self, job: dict, state: str, reason: str = "") -> None:
        job.update(state=state, finished=now(), reason=reason, proc=None, waiting_for="")
        log_event(job, state, self.qdir, reason=reason)
        self.say(f"{job['id']} {job['kind']} {state}" + (f": {reason}" if reason else ""))

    def _advance(self, job: dict) -> None:
        job["step"] += 1
        job["proc"] = None
        if job["step"] >= len(steps_of(job)):
            self._finish(job, "done")

    def _run_record(self, data: dict, job: dict, since: str) -> dict | None:
        """The Codex run the job's first step started, from `logs/dispatch.log`. For an audit it is
        the run of the job's own notes that no other job has, so that two audit jobs never take
        each other's run, whenever the scheduler comes to look."""
        audit = job["kind"] == "codex-audit"
        task = "AUDIT" if audit else job["args"]["task"]
        start = datetime.fromisoformat(since) - timedelta(seconds=1)
        runs = [e for e in self.machine.dispatches() if e.get("task") == task
                and datetime.fromisoformat(e["time"]) >= start]
        if audit:
            taken = {(o.get("codex") or {}).get("run") for o in data["jobs"] if o is not job}
            notes = set(job["args"]["notes"])
            runs = [e for e in runs if audit_run_name(e) not in taken
                    and set(e.get("fingerprints", notes)) == notes]
        return runs[-1] if runs else None

    def _step_ended(self, data: dict, job: dict) -> None:
        """The current step's command has ended (or the Codex run it waits on has)."""
        step = steps_of(job)[job["step"]]
        proc = job.get("proc")
        if step.get("wait"):
            log_event(job, "codex-ended", self.qdir, pid=job["codex"]["pid"])
            self._advance(job)
            return
        try:
            code = json.loads(Path(proc["exit"]).read_text(encoding="utf-8"))["exit"]
        except (OSError, ValueError, KeyError):
            code = None
        job["history"].append({"step": step["name"], "exit": code, "log": proc["log"],
                               "started": proc["started"], "finished": now()})
        log_event(job, "step-ended", self.qdir, step=step["name"], exit=code, log=proc["log"])
        if code == 1 and step["name"] == "audit-collect" and objections_recorded(job, proc["log"]):
            # `audit-collect` exits 1 when it records an objection: a finished audit, not a fault.
            job["step"], job["proc"] = len(steps_of(job)), None  # Its last step.
            self._finish(job, "done", f"objections recorded; see {proc['log']}")
            return
        if step["name"] == "land" and job.get("batch"):
            members = [m for m in (find(data, name) for name in job["batch"])
                       if m and m["state"] == "running" and m.get("batched_into") == job["id"]]
            job["batch"], job["batch_branches"] = [], []
            if code == 0:
                for member in members:
                    member["step"] = len(steps_of(member))
                    member["batched_into"] = ""
                    self._finish(member, "done", f"landed together with {job['id']}")
            else:
                # A gate that fails on a merge of several can't be traced to one, so each lands
                # alone, this one included, and whichever is at fault fails by itself.
                for member in [job, *members]:
                    member.update(state="waiting", proc=None, batched_into="", alone=True,
                                  waiting_for="")
                    log_event(member, "unbatched", self.qdir, leader=job["id"], exit=code)
                self.say(f"{job['id']} land: the batch of {len(members) + 1} was refused, so each "
                         f"lands alone; see {proc['log']}")
                return
        if code == TRANSIENT_EXIT and job.get("transient", 0) < TRANSIENT_TRIES:
            job["transient"] = job.get("transient", 0) + 1
            again = datetime.now(timezone.utc) + timedelta(seconds=TRANSIENT_DELAY_SECONDS)
            job["not_before"] = again.isoformat(timespec="seconds")
            job.update(state="waiting", proc=None)  # A new attempt, with its own log and lock.
            log_event(job, "requeued", self.qdir, step=step["name"], attempt=job["transient"],
                      why=last_line(proc["log"]))
            self.say(f"{job['id']} {job['kind']}: {step['name']} was refused for now "
                     f"({last_line(proc['log'])}), so it tries again after {job['not_before']}")
            return
        if code != 0:
            why = last_line(proc["log"])
            self._finish(job, "failed", f"{step['name']} exited with {code}"
                                        + (f": {why}" if why else "") + f"; see {proc['log']}")
            return
        if step["name"] in ("dispatch-audit", "dispatch"):
            record = self._run_record(data, job, proc["started"])
            if record is None:
                if step["name"] == "dispatch":  # A manual system: the prompt is in the log.
                    job["reason"] = f"no Codex run was started; see {proc['log']}"
                    job["step"] = len(steps_of(job)) - 1
                    self._finish(job, "done", job["reason"])
                    return
                self._finish(job, "failed", f"dispatch-audit started no run on record; see {proc['log']}")
                return
            job["codex"] = {"pid": record["pid"], "log": record.get("log", ""), "time": record["time"]}
            if step["name"] == "dispatch-audit" and record.get("run"):
                # Only a name the folder's own `dispatch-audit` wrote: its `audit-collect` then
                # takes `--run`. Older tools write none, and the job collects the latest run.
                job["codex"]["run"] = record["run"]
            log_event(job, "codex-started", self.qdir, pid=record["pid"], log=record.get("log", ""),
                      run=job["codex"].get("run", ""))
        self._advance(job)

    def _lost(self, job: dict) -> None:
        proc = job["proc"]
        job["history"].append({"step": proc["step"], "exit": None, "log": proc["log"],
                               "started": proc["started"], "finished": now()})
        self._finish(job, "failed", f"{proc['step']} ended with no exit status recorded (the "
                                    f"process was killed?); see {proc['log']}")

    # Starting work.
    def _taken(self, data: dict, job: dict) -> set[str]:
        """The places other running jobs hold now: the needs of a step whose command runs."""
        taken = set()
        for other in data["jobs"]:
            if other is job or other["state"] != "running":
                continue
            if other.get("proc"):
                step = steps_of(other)[other["step"]]
                needs = set(step["needs"])
                # A landing that still waits for the build slot holds nothing on main: it takes
                # the records lock only once it has the slot, so audits are collected meanwhile.
                if step["name"] == "land" and not self.machine.landing(Path(other["folder"])):
                    needs.discard("main")
                taken |= {f"{n}@{other['folder']}" if n == "main" else n for n in needs}
        return taken

    def _codex_place(self, data: dict, job: dict) -> str:
        """Why the queue's other Codex jobs leave no Codex place for this one, or an empty string.
        A `dispatch` job shares with none. Audit jobs share `AUDIT_PLACES` places, never two on one
        note, since both runs would write the note's comparison. And an audit job waits while
        another starts its run: only once that run is in `logs/dispatch.log` can the budget count
        it, and can the job that started it be told from this one. An audit job whose folder's
        tools don't name runs collects the latest run, so it shares with none either."""
        others = [o for o in data["jobs"] if o is not job and o["state"] == "running"
                  and o["kind"] in CODEX_KINDS]
        audits = [o for o in others if o["kind"] == "codex-audit"]
        if others and (job["kind"] != "codex-audit" or len(audits) < len(others)):
            return "another Codex job of the queue is running"
        if others and not self.machine.named_runs(Path(job["folder"])):
            return ("another Codex job of the queue is running, and this job's folder has tools "
                    "from before audit runs had names, so it runs with no other")
        for other in audits:
            # By its folder's tools, and by the run it started, if that is on record by now.
            if not self.machine.named_runs(Path(other["folder"])) or (
                    other.get("codex") and other["step"] > 0 and not other["codex"].get("run")):
                return (f"{other['id']} runs with tools from before audit runs had names, so no "
                        f"other audit job runs beside it")
        if len(audits) >= AUDIT_PLACES:
            return f"{AUDIT_PLACES} Codex audit jobs of the queue are running"
        for other in audits:
            shared = sorted(set(job["args"]["notes"]) & set(other["args"]["notes"]))
            if shared:
                return f"{other['id']} is auditing {', '.join(shared)}"
        starting = [o["id"] for o in audits if o["step"] == 0]
        return f"{starting[0]} is starting its audit run" if starting else ""

    def _blocker(self, data: dict, job: dict) -> str:
        """Why the job's next step can't start now, or an empty string."""
        again = _moment(job.get("not_before"))
        if again and datetime.now(timezone.utc) < again:
            return f"refused for now, and tries again after {job['not_before']}"
        if job["state"] == "waiting":
            for name in job["after"]:
                other = find(data, name)
                if other is None or other["state"] == "cancelled":
                    return f"FAIL:{name} was cancelled"
                if other["state"] == "failed":
                    return f"waits for {name}, which failed: retry or cancel it"
                if other["state"] != "done":
                    return f"waits for {name}"
        if not Path(job["folder"]).is_dir():
            # A landing deletes the worktree of the branch it lands. Starting a step there raised
            # FileNotFoundError and stopped the scheduler, with every other job (5 December 2026).
            return (f"FAIL:its folder, {job['folder']}, no longer exists: queue the job again "
                    f"where the work now is")
        taken = self._taken(data, job)
        if job["state"] == "waiting" and job["kind"] in CODEX_KINDS:
            place = self._codex_place(data, job)
            if place:
                return place
            # The runs of the queue's own jobs, which are no reason to wait.
            own = {o["codex"]["pid"] for o in data["jobs"]
                   if o["state"] == "running" and o.get("codex")}
            latest = {}
            for entry in self.machine.dispatches():  # As `live_run`: a task's latest run only.
                latest[entry.get("task")] = entry
            live = [e for e in latest.values() if e.get("pid") not in own
                    and self.machine.is_alive(e.get("pid", -1)) and self.machine.is_codex(e["pid"])]
            if live:
                return f"a Codex run started outside the queue is live: process {live[-1]['pid']}"
            if self.machine.codex_processes(own):
                return "a Codex process is running outside the queue"
            refusal = self.machine.budget_refusal()
            if refusal:
                return f"the Codex budget: {refusal.splitlines()[0]}"
        step = steps_of(job)[job["step"]]
        folder = Path(job["folder"])
        if step["name"] == "land" and self.machine.landing_waiting():
            return "another landing is running or waiting on this machine"
        if "main" in step["needs"]:
            if f"main@{job['folder']}" in taken:
                return "another queue job is committing on main"
            record = self.machine.landing(folder)
            if record:
                return f"a landing holds main (process {record.get('pid', '?')})"
        if "slot" in step["needs"]:
            if "slot" in taken:
                return "another queued landing is running"
            # A landing starts even while the slot is held: it takes its place at the front of the
            # slot's line (`buildlock`), which it can't do while it waits here. Before that line
            # existed the queue waited for a free slot, and other waiters kept taking it first.
        for need in step["needs"]:
            if need.startswith("branch:") and need in taken:
                return f"another queue job works on {need[7:]}"
        if step["name"] == "audit-collect" and not (job.get("codex") or {}).get("run"):
            # A job started before runs had names: `audit-collect` would collect the latest run.
            runs = [e for e in self.machine.dispatches() if e.get("task") == "AUDIT"]
            if runs and job.get("codex") and runs[-1].get("pid") != job["codex"]["pid"]:
                return (f"FAIL:another audit run (process {runs[-1]['pid']}) started after this "
                        f"job's, so audit-collect would record that one instead")
        return ""

    def _spawn(self, job: dict) -> None:
        step = steps_of(job)[job["step"]]
        logs = self.qdir / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        stem = f"{job['id']}-{job['step'] + 1}-{step['name']}-a{job['attempts']}"
        log, exit_file, lock = logs / f"{stem}.log", logs / f"{stem}.exit", logs / f"{stem}.lock"
        argv = command_of(job, step["name"], self.machine)
        fd = os.open(lock, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            env = {k: v for k, v in os.environ.items() if k != "MFG_SLOT_TOKEN"}
            with open(log, "ab") as output:
                output.write(f"$ {shlex.join(argv)}\n(in {job['folder']}, at {now()})\n".encode())
                output.flush()
                child = subprocess.Popen(
                    [sys.executable, str(HERE), "_exec", str(exit_file), str(fd), "--", *argv],
                    cwd=job["folder"], env=env, stdin=subprocess.DEVNULL, stdout=output,
                    stderr=subprocess.STDOUT, pass_fds=(fd,), start_new_session=True)
        finally:
            os.close(fd)  # The child holds the lock now.
        self.children.append(child)
        job["proc"] = {"step": step["name"], "pid": child.pid, "log": str(log),
                       "exit": str(exit_file), "lock": str(lock), "started": now(),
                       "argv": argv}
        log_event(job, "step-started", self.qdir, step=step["name"], pid=child.pid, log=str(log),
                  argv=argv)
        self.say(f"{job['id']} {job['kind']}: started {step['name']} (process {child.pid}), "
                 f"logging to {log}")

    def _try_start(self, data: dict, job: dict) -> bool:
        """Start the job's next step if nothing stops it. Returns whether it started."""
        blocker = self._blocker(data, job)
        if blocker.startswith("FAIL:"):
            self._finish(job, "failed", blocker[5:])
            return False
        if blocker:
            if job["waiting_for"] != blocker:
                job["waiting_for"] = blocker
                log_event(job, "blocked", self.qdir, why=blocker)
            return False
        job["waiting_for"] = ""
        if job["state"] == "waiting":
            job.update(state="running", attempts=job["attempts"] + 1,
                       started=job["started"] or now())
            log_event(job, "running", self.qdir, attempt=job["attempts"])
        self._gather(data, job)
        self._spawn(job)
        return True

    def _gather(self, data: dict, job: dict) -> None:
        """Let a landing of branches take along the other branch landings that are ready, so that
        the gates run once for all of them (`land --branch a --branch b`). The others run as part
        of this job and end with it. If the batch is refused, each then lands alone."""
        job["batch"], job["batch_branches"] = [], []
        if steps_of(job)[job["step"]]["name"] != "land" or not job["args"].get("branches") \
                or job.get("alone"):
            return
        folder = Path(job["folder"])

        def audited(branches: list[str]) -> bool:
            return any(self.machine.carries_audits(folder, branch) for branch in branches)
        if audited(job["args"]["branches"]):
            return  # It brings audits of its own tree, so it lands alone.
        taken = set(job["args"]["branches"])
        for other in in_order(data["jobs"]):
            if other is job or other["state"] != "waiting" or other["kind"] != "land" \
                    or not other["args"].get("branches") or other.get("alone") \
                    or other["folder"] != job["folder"] or taken & set(other["args"]["branches"]):
                continue
            again = _moment(other.get("not_before"))
            if (again and datetime.now(timezone.utc) < again) or any(
                    (find(data, name) or {}).get("state") != "done" for name in other["after"]):
                continue
            if audited(other["args"]["branches"]):
                continue
            other.update(state="running", batched_into=job["id"], waiting_for="",
                         started=other["started"] or now())
            log_event(other, "batched", self.qdir, leader=job["id"])
            job["batch"].append(other["id"])
            job["batch_branches"] += other["args"]["branches"]
            taken |= set(other["args"]["branches"])
        if job["batch"]:
            self.say(f"{job['id']} land: taking {', '.join(job['batch'])} along, on one run of "
                     f"the gates")

    def step(self) -> None:
        """Look at every job once: finish what ended, and start what may start."""
        for child in self.children:
            child.poll()  # Reap.
        self.children = [c for c in self.children if c.returncode is None]
        with locked(self.qdir) as data:
            for name in close_external(data, self.qdir):
                self.say(f"{name} external-audit: every note is recorded, so it is done")
            for job in data["jobs"]:
                if job["state"] != "running" or job["kind"] in EXTERNAL_KINDS:
                    continue  # An external-audit job runs no command, and is closed above.
                if job.get("batched_into"):
                    leader = find(data, job["batched_into"])
                    if not leader or leader["state"] != "running" or job["id"] not in leader.get("batch", []):
                        # Its leader was cancelled or lost: it waits again, by itself.
                        job.update(state="waiting", batched_into="", waiting_for="")
                        log_event(job, "unbatched", self.qdir, leader=(leader or {}).get("id", ""))
                    continue
                status = self.inspect(job)
                if status == "finished":
                    self._step_ended(data, job)
                elif status == "lost":
                    self._lost(job)
            for job in in_order(data["jobs"]):  # By priority, then in the order they were added.
                if job["kind"] in EXTERNAL_KINDS:
                    continue
                if job.get("batched_into") and job["state"] == "running":
                    continue  # It runs as part of its leader's landing.
                if job["state"] == "waiting" or (job["state"] == "running" and self.inspect(job) == "idle"):
                    self._try_start(data, job)

    def loop(self, poll: float = POLL_SECONDS, once: bool = False,
             snapshot: Callable[[], dict] = tools_snapshot) -> bool:
        """Run until stopped. Returns True if it stopped because the tools' code changed on disk,
        so that whoever started it starts it again with the new code: a scheduler that ran for a
        day kept the rules of the day before (4 December 2026). The steps it started go on, and
        the next scheduler finds them, as after any restart."""
        self.acquire()
        stop = []
        code = snapshot()
        reload = False
        previous = signal.signal(signal.SIGTERM, lambda *_: stop.append(True))
        try:
            log_event(None, "scheduler-started", self.qdir, pid=os.getpid(), once=once)
            for line in self.reconcile():
                self.say(line)
            kept = 0.0
            while True:
                if not once and time.monotonic() - kept >= HOUSEKEEPING_SECONDS:
                    kept = time.monotonic()
                    self.machine.housekeeping()
                self.step()
                if once or stop:
                    break
                if snapshot() != code:
                    reload = True
                    self.say("The tools have changed, so the scheduler starts again with them.")
                    break
                time.sleep(poll)
        except KeyboardInterrupt:
            pass
        finally:
            signal.signal(signal.SIGTERM, previous)
            log_event(None, "scheduler-stopped", self.qdir, pid=os.getpid(), reload=reload)
            self.release()
        return reload


# Reading it --------------------------------------------------------------------------------------

def summary(qdir: Path | None = None, finished: int = 10) -> dict:
    """What the queue holds, for `queue show --json`, `watch` and the dashboard."""
    data = read_state(qdir)
    jobs = data["jobs"]
    live = [j for j in jobs if j["state"] not in FINISHED]
    ended = sorted((j for j in jobs if j["state"] in FINISHED), key=lambda j: j["finished"])[-finished:]
    def view(job: dict) -> dict:
        steps = steps_of(job)
        current = steps[min(job["step"], len(steps) - 1)]["name"]
        proc = job.get("proc") or {}
        waiting_for, step = job["waiting_for"], current if job["state"] == "running" else ""
        if job.get("batched_into") and job["state"] == "running":
            waiting_for, step = f"lands together with {job['batched_into']}", ""
        if job["kind"] in EXTERNAL_KINDS and job["state"] not in FINISHED:
            pending = [a for a in job["after"] if (find(data, a) or {}).get("state") != "done"]
            waiting_for = f"waits for {', '.join(pending)}" if pending else external_status(job)
            step = ""
        return {"id": job["id"], "kind": job["kind"], "what": describe_args(job),
                "state": job["state"], "step": step,
                "after": job["after"], "waiting_for": waiting_for, "reason": job["reason"],
                "created": job["created"], "started": job["started"], "finished": job["finished"],
                "priority": job.get("priority", PRIORITY),
                "attempts": job["attempts"], "log": proc.get("log") or (
                    job["history"][-1]["log"] if job.get("history") else ""),
                "codex_pid": (job.get("codex") or {}).get("pid"), "folder": job["folder"],
                "system": job["args"].get("system", "")}
    live = in_order(live)
    return {"scheduler": scheduler_holder(qdir), "jobs": [view(j) for j in live],
            "finished": [view(j) for j in ended], "dir": str(qdir or queue_dir())}


def show_lines(view: dict) -> list[str]:
    holder = view["scheduler"]
    lines = [f"Scheduler: running, process {holder.get('pid', '?')}, since {holder.get('since', '?')}"
             if holder is not None else "Scheduler: not running (start it with `mfg.py run`)"]
    if not view["jobs"]:
        lines.append("No job waits or runs.")
    for job in view["jobs"]:
        line = f"{job['id']} {job['kind']} {job['what']}: {job['state']}"
        if job.get("priority", PRIORITY) != PRIORITY and job["state"] == "waiting":
            line += f", priority {job['priority']}"
        if job["step"]:
            line += f", at {job['step']}"
        if job["waiting_for"]:
            line += f" ({job['waiting_for']})"
        lines.append(line)
        if job["log"] and job["state"] == "running":
            lines.append(f"    log {job['log']}")
    if view["finished"]:
        lines.append("Recently finished:")
        for job in view["finished"]:
            lines.append(f"{job['id']} {job['kind']} {job['what']}: {job['state']} {job['finished']}"
                         + (f" ({job['reason']})" if job["reason"] else ""))
    return lines


# refresh-branch ----------------------------------------------------------------------------------

def git(folder: Path, *args: str, input: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True, input=input)


def stage(folder: Path, number: int, path: str) -> str | None:
    shown = git(folder, "show", f":{number}:{path}")
    return shown.stdout if shown.returncode == 0 else None


def _note_resolution(base: str | None, ours: str, theirs: str) -> str | None:
    """A note whose bodies merge trivially, with main's generated section, or None."""
    def body(text):
        return text.split(GENERATED_START)[0].rstrip()
    if body(ours) == body(theirs) or (base is not None and body(ours) == body(base)):
        merged = body(theirs)
    elif base is not None and body(theirs) == body(base):
        merged = body(ours)
    else:
        return None
    generated = theirs.split(GENERATED_START, 1)[1] if GENERATED_START in theirs else (
        ours.split(GENERATED_START, 1)[1] if GENERATED_START in ours else None)
    return merged + "\n\n" + GENERATED_START + generated if generated is not None else merged + "\n"


def written_proof(text: str, beside_json: bool = False) -> bool:
    """As `proofs.written`, which the tests compare with this copy: whether a proof page is a
    written proof, and not a proof record that the tools write whole."""
    if beside_json:
        return True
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


# A conflicted path that resolves to its deletion, as main deleted it.
DELETED = "\0deleted"


def resolve(folder: Path, path: str) -> tuple[str | None, str]:
    """The resolved text of a conflicted path under the record-only rules, and the rule used; or
    None and why it isn't mechanical; or `DELETED` if main's deletion stands. Ours is the branch,
    theirs is main."""
    base, ours, theirs = (stage(folder, n, path) for n in (1, 2, 3))
    if path.startswith("vault/_proofs/") and path.endswith(".proof.md"):
        json_path = path.removesuffix(".md") + ".json"
        beside = (folder / json_path).exists() or any(
            git(folder, "cat-file", "-e", f"{ref}:{json_path}").returncode == 0
            for ref in ("HEAD", "MERGE_HEAD"))
        if not any(written_proof(t, beside) for t in (ours, theirs) if t is not None):
            # Every side is a proof record, which a landing regenerates from its own export.
            if theirs is None:
                return DELETED, "main deleted this proof record"
            return theirs, "main's proof record, regenerated at landing"
    if ours is None or theirs is None:
        return None, "deleted on one side"
    if path.startswith("reviews/") and (path.endswith(".json") or COMPARISON.fullmatch(path)):
        note = ""
        if path.endswith(".json"):
            with contextlib.suppress(ValueError):
                mine, main = json.loads(ours), json.loads(theirs)
                dropped = [e for e in mine if e not in main] if isinstance(mine, list) else []
                if dropped:
                    note = f"; {len(dropped)} entries only the branch had were dropped"
        return theirs, "main's record" + note
    if path == "docs/ledger.csv":
        return theirs, "main's ledger, rewritten at landing"
    if path == "docs/SPEC_CHANGES.md":
        merged = _union(folder, base or "", ours, theirs)
        return merged, "both sides' entries"
    if path.startswith("vault/") and path.endswith(".md"):
        text = _note_resolution(base, ours, theirs)
        if text is not None:
            return text, "main's generated section"
        return None, "both sides changed the note's text"
    return None, "not a record"


def _union(folder: Path, base: str, ours: str, theirs: str) -> str:
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for name, text in (("ours", ours), ("base", base), ("theirs", theirs)):
            p = Path(tmp) / name
            p.write_text(text, encoding="utf-8")
            paths.append(str(p))
        return subprocess.run(["git", "merge-file", "-p", "--union", *paths], capture_output=True,
                              text=True).stdout


def separate_clone(folder: Path) -> bool:
    """Whether `folder` is a clone of a local checkout, such as a delegated clone made by
    `mfg.py delegate`, rather than a checkout or one of its worktrees, which share their refs. A
    clone has its own `.git` folder and an `origin` that is a folder on this machine."""
    if not (folder / ".git").is_dir():
        return False  # A worktree has a `.git` file.
    origin = git(folder, "remote", "get-url", "origin").stdout.strip()
    return bool(origin) and Path(origin).expanduser().is_dir()


def refresh_branch(folder: Path, branch: str, base: str = "main", say=print) -> int:
    """Merge `base` into `branch`, checked out in `folder`, resolving record-only conflicts.
    Anything else aborts the merge and fails, leaving the branch as it was."""
    if branch == base:
        say(f"Refused: {branch} is {base} itself.")
        return 2
    current = git(folder, "branch", "--show-current").stdout.strip()
    if current != branch:
        say(f"Refused: {folder} has {current or 'no branch'} checked out, not {branch}.")
        return 2
    if git(folder, "status", "--porcelain", "--untracked-files=no").stdout.strip():
        say(f"Refused: {folder} has uncommitted changes to tracked files.")
        return 2
    target = base
    if separate_clone(folder):
        # A delegated clone is its own repository, so its `main` is stale: bring the main
        # checkout's `main` first, from the clone's `origin`, which is the main checkout.
        fetched = git(folder, "fetch", "-q", "origin", base)
        if fetched.returncode != 0:
            say(f"Refused: couldn't fetch {base} from {folder}'s origin:\n{fetched.stderr}")
            return 1
        target = "FETCH_HEAD"
    merged = git(folder, "merge", "--no-ff", "--no-edit", target)
    if merged.returncode == 0:
        say(merged.stdout.strip() or f"Merged {base} into {branch}.")
        return 0
    conflicted = [p for p in git(folder, "diff", "--name-only", "--diff-filter=U", "-z").stdout.split("\0") if p]
    if not conflicted:
        git(folder, "merge", "--abort")
        say(f"The merge failed with no conflict to resolve, so it was aborted:\n{merged.stdout}{merged.stderr}")
        return 1
    resolutions, refused = [], []
    for path in conflicted:
        text, rule = resolve(folder, path)
        if text is None:
            refused.append(f"{path}: {rule}")
        else:
            resolutions.append((path, text, rule))
    if refused:
        git(folder, "merge", "--abort")
        say(f"Stopped: these conflicts need a person or an agent, so the merge was aborted and "
            f"{branch} is unchanged:\n- " + "\n- ".join(refused))
        return 1
    for path, text, rule in resolutions:
        if text == DELETED:
            git(folder, "rm", "-q", "--", path)
        else:
            (folder / path).write_text(text, encoding="utf-8")
            git(folder, "add", "--", path)
        say(f"Resolved {path}: {rule}.")
    message = (f"Merge {base} into {branch}\n\nRecord-only conflicts resolved by `mfg.py queue`:\n"
               + "".join(f"- {p}: {r}\n" for p, _, r in resolutions) + "\nAgent: mfg.py")
    committed = git(folder, "commit", "-q", "-F", "-", input=message)
    if committed.returncode != 0:
        git(folder, "merge", "--abort")
        say(f"The merge commit failed, so the merge was aborted:\n{committed.stderr}")
        return 1
    say(f"Merged {base} into {branch}, resolving {len(resolutions)} record conflicts.")
    return 0


# The wrapper -------------------------------------------------------------------------------------

def _exec(exit_file: Path, fd: int, argv: list[str]) -> int:
    """Run a step's command, holding the step's lock (descriptor `fd`, which the command inherits
    too), and record its exit status before letting go."""
    try:
        # Unbuffered, so that a step's log shows its progress while it runs, not only at its end.
        child = subprocess.Popen(argv, pass_fds=(fd,), env=dict(os.environ, PYTHONUNBUFFERED="1"))
    except OSError as error:
        print(f"Can't run {argv[0]}: {error}", flush=True)
        code = 127
    else:
        signal.signal(signal.SIGTERM, lambda *_: child.terminate())
        while True:
            try:
                code = child.wait()
                break
            except InterruptedError:
                continue
    temporary = exit_file.with_suffix(".tmp")
    temporary.write_text(json.dumps({"exit": code, "finished": now()}), encoding="utf-8")
    os.replace(temporary, exit_file)
    return code


def main(argv: list[str]) -> int:
    if argv and argv[0] == "_exec":
        separator = argv.index("--")
        return _exec(Path(argv[1]), int(argv[2]), argv[separator + 1:])
    if argv and argv[0] == "refresh-branch":
        # Before the merge, for the job's log: which audits it may invalidate. It only reads.
        with contextlib.suppress(OSError, subprocess.SubprocessError):
            said = subprocess.run([sys.executable, str(HERE.parent / "mfg.py"), "audits-at-risk"],
                                  env=dict(os.environ, MFG_ROOT=str(Path.cwd())),
                                  capture_output=True, text=True, timeout=300)
            print(said.stdout.strip() or said.stderr.strip()[-500:], flush=True)
        return refresh_branch(Path.cwd(), argv[argv.index("--branch") + 1])
    print("usage: workqueue.py _exec <exit-file> <fd> -- <command> | refresh-branch --branch <b>",
          file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
