"""The machine's one build slot. Standard library only.

This Mac runs one Lean/Mathlib build at a time, and everything that builds takes this lock: the
tools (`check`, `export`, `collect`, `land`, a rebuild before an approval), and anyone else through
`mfg.py with-slot -- lake build ...`.

Mechanism: `fcntl.flock` on one file, held on an open descriptor for the holder's whole life.
Why not `O_CREAT | O_EXCL`: such a lock file outlives a crashed holder and has to be judged stale
by looking at a pid, and two takers can both judge it stale and both remove it. With `flock` the
kernel is the judge: it drops the lock when the holder dies, however it dies, and exactly one
non-blocking `flock` succeeds. So a stale lock needs no clean-up and has no takeover race. The
descriptor is close-on-exec, which Python gives by default, so `lake` and its children never hold
it: it lasts as long as the Python process, and the slot is free once that process ends.

The holder writes who it is into the file (pid, command, working directory, start time, purpose,
token, and optionally `landing`). The text is only information. Whether the lock is held is
always decided by trying `flock`, so text left by a dead holder is ignored.

Re-entrancy: the holder puts its token in the environment variable `MFG_SLOT_TOKEN`, which its
children inherit. A process that finds its own token in the file, with the lock still held, goes
ahead without taking it again. If the lock isn't held, a token in the environment is stale and
ignored.

`landing` records that a landing of that checkout is in progress. A commit on `main` during one
makes the landing's final fast-forward fail, so committing commands call `wait_for_landing`.

The lock file is `~/WorkLocal/lean4mfg/build.lock`. `MFG_BUILD_LOCK` names another file, for tests.

Two smaller locks sit beside it, each a `flock` on its own file and each with its own token:

- `light` (`light.lock`, `light-2.lock`, `light-3.lock`, `MFG_LIGHT_TOKEN`): the machine's
  `LIGHT_PLACES` places for builds known to be small, such as one module, which may run beside
  the build slot's holder. Measured on 2 December 2026 on the 48 GB machine: a one-module build
  takes one `lean` process of about 5 GB, and a full check leaves about 18 GB available, so two
  full jobs don't fit. There was one place until 4 December 2026. Most of a landing is one
  process on one core, so several small builds fit beside it when memory allows, and `with-slot
  --light` decides that from the memory available, since nothing can know beforehand that a
  build is small. Waiters for a place share one line, and each takes whichever place is free.
- `records` (`records.lock`, `MFG_RECORDS_TOKEN`): held by whatever commits on `main` without
  compiling: the commands that record audits and approvals, a merge, and a landing while it runs.
  So those wait for each other and for a running landing, and not for a check in some worktree.

The order is `records` before the build slot: a recording command may take the build slot under
`records`, to rebuild a stale export. A landing is the one exception, in `hold_for_landing`: it
waits for the build slot holding nothing, so that audits are recorded and branches merged while
it waits, and takes `records` under the slot. It never waits there for longer than a short grace,
and gives the slot back if `records` stays taken, so the two still can't wait on each other.
Until 4 December 2026 a landing took `records` first and kept it while it waited for the slot,
sometimes for an hour, and nothing could be recorded meanwhile. A process that asks for `light`
or `records` inside the build slot's holder goes ahead without taking it, as it does for the slot
itself, unless it asks with `under_slot`.

A process that can't open the lock file goes ahead without the slot, saying so. That is a worker
in a sandbox that may write only inside its own clone, such as Codex's: refusing would stop it from
checking its own modules at all, and it could never have taken the slot. A caller that asks with
`require` is refused instead, with `SlotUnreachable`: the full `check` and `full-replay` do, since
they build and check everything. On 15 December 2026 a sandboxed Codex ran a full check beside
the slot's holder, one challenge check took 66 GB of the 48 GB machine, swap filled the disk, and
macOS stopped services for 15 minutes. So a sandboxed worker builds and checks its own modules,
and leaves the full check to the landing.
"""
from __future__ import annotations

import contextlib
import fcntl
import json
import os
import shlex
import signal
import sys
import threading
import time
import uuid
from datetime import datetime, timezone
from pathlib import Path

TOKEN_VARIABLE = "MFG_SLOT_TOKEN"
PATH_VARIABLE = "MFG_BUILD_LOCK"
POLL_SECONDS = 5.0
LIGHT_PLACES = 3
# Each kind of lock: its file, beside the build lock, the variable carrying its token, its name.
KINDS = {"build": (None, TOKEN_VARIABLE, "the build slot"),
         "light": ("light.lock", "MFG_LIGHT_TOKEN", "the light build place"),
         "records": ("records.lock", "MFG_RECORDS_TOKEN", "the records lock")}


class SlotTimeout(RuntimeError):
    """The slot stayed taken for the whole time the caller was willing to wait."""


class SlotUnreachable(RuntimeError):
    """The lock file can't be opened, and the caller asked, with `require`, not to go on
    without it."""


def lock_path(kind: str = "build") -> Path:
    named = os.environ.get(PATH_VARIABLE)
    path = Path(named) if named else Path.home() / "WorkLocal" / "lean4mfg" / "build.lock"
    return path if kind == "build" else path.with_name(KINDS[kind][0])


def lock_paths(kind: str = "build") -> list[Path]:
    """Every file of the lock: one, except for `light`, which has `LIGHT_PLACES` places."""
    first = lock_path(kind)
    if kind != "light":
        return [first]
    return [first] + [first.with_name(f"{first.stem}-{n}{first.suffix}")
                      for n in range(2, LIGHT_PLACES + 1)]


def _open(path: Path) -> int:
    path.parent.mkdir(parents=True, exist_ok=True)
    return os.open(path, os.O_RDWR | os.O_CREAT, 0o644)


def _read(fd: int) -> dict:
    try:
        raw = os.pread(fd, 65536, 0)
        record = json.loads(raw.decode("utf-8"))
        return record if isinstance(record, dict) else {}
    except (OSError, ValueError):
        return {}  # Empty, or caught between truncating and writing.


def _locked(fd: int) -> bool:
    """Whether someone holds the lock, found by trying to take it."""
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    fcntl.flock(fd, fcntl.LOCK_UN)
    return False


def holder(path: Path | None = None, kind: str = "build") -> dict | None:
    """Who holds the slot now, or None if it's free. A holder that left no readable record is
    `{}`, which is still a holder. `kind` names one of the other locks instead, and for `light`
    this is the holder of the first place that is taken."""
    found = holders(path, kind)
    return found[0] if found else None


EMPTY_RECORD_TRIES = 4
EMPTY_RECORD_PAUSE = 0.05


def holders(path: Path | None = None, kind: str = "build") -> list[dict]:
    """Who holds each place of the lock now: at most one, except for `light`."""
    found = []
    for place in ([path] if path else lock_paths(kind)):
        try:
            fd = _open(place)
        except OSError:
            continue  # Out of reach from here, so nothing can be said about it.
        try:
            if _locked(fd):
                record = _read(fd)
                # A holder writes its record just after it takes the lock, and empties it just
                # before it lets go, so an empty one is looked at again before it is reported.
                for _ in range(EMPTY_RECORD_TRIES):
                    if record or not _locked(fd):
                        break
                    time.sleep(EMPTY_RECORD_PAUSE)
                    record = _read(fd)
                found.append(record)
        finally:
            os.close(fd)
    return found


def mine(record: dict | None, kind: str = "build") -> bool:
    """Whether this process is the holder or one of its children."""
    token = os.environ.get(KINDS[kind][1])
    return bool(token and record and record.get("token") == token)


def describe(record: dict) -> str:
    if not record:
        return "someone (no details recorded)"
    text = f"{record.get('command', '?')} (pid {record.get('pid', '?')}) in {record.get('cwd', '?')}"
    text += f", since {record.get('since', '?')}"
    if record.get("purpose"):
        text += f", for {record['purpose']}"
    if record.get("landing"):
        text += f"; landing on main of {record['landing']}"
    return text


class Slot:
    """A held lock. `update` adds to the record, such as `landing`."""

    def __init__(self, fd: int | None, record: dict):
        self.fd = fd
        self.record = record

    def update(self, **fields: str) -> None:
        if self.fd is None:  # Re-entered: the outer holder owns the record.
            return
        self.record.update(fields)
        data = json.dumps(self.record).encode("utf-8")
        os.ftruncate(self.fd, 0)
        os.pwrite(self.fd, data, 0)


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")


@contextlib.contextmanager
def hold(purpose: str = "", timeout: float | None = None, poll: float = POLL_SECONDS,
         command: str | None = None, landing: str | None = None, say=print,
         kind: str = "build", under_slot: bool = False, require: bool = False):
    """Hold the slot for the body, waiting for it first. `kind` `light` or `records` holds that
    lock instead, and inside the build slot's holder it holds nothing, since the holder covers
    it, unless `under_slot` asks for the lock itself. `timeout` None waits for as long as it
    takes, and raises `SlotTimeout` after that many seconds otherwise. One line says who has the
    slot when waiting starts. Released on any exit, and SIGTERM becomes `SystemExit` meanwhile,
    so that it runs the release (a killed process loses the lock anyway). A lock file that can't
    be opened is passed by, saying so, unless `require` asks to raise `SlotUnreachable` then."""
    paths = lock_paths(kind)
    path = paths[0]
    variable, name = KINDS[kind][1], KINDS[kind][2]
    if kind != "build" and not under_slot and mine(holder()):
        yield Slot(None, {})
        return
    fds: list[int] = []
    try:
        for place in paths:
            fds.append(_open(place))
    except OSError as error:
        for opened in fds:
            with contextlib.suppress(OSError):
                os.close(opened)
        if require:
            raise SlotUnreachable(f"Can't reach {name} at {path} "
                                  f"({error.strerror or error}).") from error
        say(f"Can't reach {name} at {path} ({error.strerror or error}), so going ahead "
            f"without it.")
        yield Slot(None, {})
        return
    try:
        if any(mine(_read(place), kind) and _locked(place) for place in fds):
            yield Slot(None, {})
            return
        fd = fds[0]
        deadline = None if timeout is None else time.monotonic() + timeout
        said = False
        ticket, joined = None, False
        try:
            while True:
                # In line, it tries only when first. Not in line, only when no one is, so that a
                # newcomer can't take the lock between a release and the next waiter's try.
                if _first(ticket) if joined else not _live_tickets(queue_dir(path)):
                    taken = _take(fds)
                    if taken is not None:
                        fd = taken
                        break
                if not joined:  # Only once the lock is found taken or queued for.
                    ticket = _Ticket.join(path, landing=bool(landing),
                                          about=command or shlex.join(sys.argv))
                    joined = True
                if not said:
                    say(f"Waiting for {name}, held by {describe(_read(fd))}.")
                    said = True
                if deadline is not None and time.monotonic() >= deadline:
                    raise SlotTimeout(f"{name[0].upper()}{name[1:]} stayed taken by "
                                      f"{describe(_read(fd))}.")
                time.sleep(poll if deadline is None else max(0.0, min(poll, deadline - time.monotonic())))
        finally:
            if ticket is not None:
                ticket.leave()
        token = uuid.uuid4().hex
        slot = Slot(fd, {"pid": os.getpid(), "command": command or shlex.join(sys.argv),
                         "cwd": os.getcwd(), "since": _utc_now(), "at": time.time(),
                         "purpose": purpose,
                         "token": token, **({"landing": landing} if landing else {})})
        slot.update()
        if kind == "build":  # At once, so that the line is shown in its real order meanwhile.
            _note_last(path, bool(landing))
        before = os.environ.get(variable)
        os.environ[variable] = token
        old_handler = None
        if threading.current_thread() is threading.main_thread():
            old_handler = signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
        try:
            yield slot
        finally:
            if old_handler is not None:
                signal.signal(signal.SIGTERM, old_handler)
            if before is None:
                os.environ.pop(variable, None)
            else:
                os.environ[variable] = before
            if kind == "build":
                _note_last(path, bool(slot.record.get("landing")))
            os.ftruncate(fd, 0)
            fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        for opened in fds:
            with contextlib.suppress(OSError):
                os.close(opened)


def _take(fds: list[int]) -> int | None:
    """Take the first free place among `fds`, and return it, or None if all are taken."""
    for fd in fds:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return fd
        except BlockingIOError:
            continue
    return None


RECORDS_GRACE_SECONDS = 60.0


@contextlib.contextmanager
def hold_for_landing(purpose: str, landing: str, grace: float = RECORDS_GRACE_SECONDS,
                     poll: float = POLL_SECONDS, say=print):
    """The two locks of a landing: the build slot, marked as a landing on `landing`'s main, and
    `records` under it. Each round waits, holding nothing, until `records` is free, then for the
    build slot, first in its line, and then takes `records`, for at most `grace` seconds. A
    recording command that is only committing ends within that time. One that itself waits for
    the build slot, to rebuild an export, never would: the landing then gives the slot back,
    which lets that command through, and starts the round again."""
    said = False
    while True:
        while (record := holder(kind="records")) is not None and not mine(record, "records"):
            if not said:
                say(f"Waiting for the records lock before queueing for the build slot, held by "
                    f"{describe(record)}.")
                said = True
            time.sleep(poll)
        with contextlib.ExitStack() as stack:
            stack.enter_context(hold(purpose, poll=poll, landing=landing, say=say))
            try:
                stack.enter_context(hold(purpose, timeout=grace, poll=min(poll, 1.0), say=say,
                                         kind="records", under_slot=True))
            except SlotTimeout:
                say("The records lock stayed taken, so the landing gives the build slot back "
                    "and waits again.")
                said = False
                continue
            yield
            return


# The queue of waiters. Without it, whoever retried first after a release won, so a landing could
# wait for hours while audits and checks from other worktrees kept taking the slot (2 December
# 2026). Each waiter holds an `flock` on a ticket file in `<lock>.queue/` beside the lock, from
# when it first finds the lock taken until it gets it or gives up, and takes the lock only when its
# ticket is first among the live ones. A landing's ticket sorts before every other, and the rest
# go in order of arrival, with one exception, made on 4 December 2026: when the lock's last holder
# was a landing, the first waiter that isn't a landing goes next, and the landings after it. The
# scheduler queued landing after landing that day, and ten builds of other sessions waited for
# more than three hours behind them. So landings and other work now alternate while both wait,
# and a landing still never waits for more than one other job. The last holder is remembered by
# the file `.last-landing` in the queue folder, written when the lock is taken and when it is freed. A ticket whose `flock` can be taken belongs to a dead waiter, and
# whoever finds it removes it. A waiter that can't write the queue folder, such as a sandboxed
# worker, waits as before, without a ticket.

def queue_dir(path: Path) -> Path:
    return path.with_name(path.stem + ".queue")


class _Ticket:
    def __init__(self, fd: int, path: Path):
        self.fd = fd
        self.path = path

    @classmethod
    def join(cls, lock: Path, landing: bool, about: str) -> "_Ticket | None":
        folder = queue_dir(lock)
        rank = "0" if landing else "1"
        name = f"{rank}-{time.time_ns():020d}-{os.getpid()}-{uuid.uuid4().hex[:8]}"
        try:
            folder.mkdir(parents=True, exist_ok=True)
            # Locked under a hidden name and then renamed, so no one sees an unlocked ticket and
            # takes it for a dead one.
            hidden = folder / f".{name}"
            fd = os.open(hidden, os.O_RDWR | os.O_CREAT, 0o644)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            os.write(fd, json.dumps({"pid": os.getpid(), "command": about,
                                     "since": _utc_now(), "landing": landing}).encode("utf-8"))
            os.rename(hidden, folder / name)
        except OSError:
            return None
        return cls(fd, folder / name)

    def leave(self) -> None:
        with contextlib.suppress(OSError):
            os.unlink(self.path)
        with contextlib.suppress(OSError):
            os.close(self.fd)


def _live_tickets(folder: Path) -> list[Path]:
    """The tickets of waiters still alive, first in line first, removing those of dead ones."""
    try:
        names = sorted(n for n in os.listdir(folder) if not n.startswith("."))
    except OSError:
        return []
    live = []
    for name in names:
        ticket = folder / name
        try:
            fd = os.open(ticket, os.O_RDWR)
        except OSError:
            continue  # Gone meanwhile.
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            live.append(ticket)  # Its waiter holds it.
        else:
            with contextlib.suppress(OSError):
                os.unlink(ticket)  # Its waiter died.
        finally:
            os.close(fd)
    return live


LAST_LANDING = ".last-landing"


def _note_last(lock: Path, landing: bool) -> None:
    """Remember, for the order of the waiters, whether the build slot's last holder was a landing."""
    marker = queue_dir(lock) / LAST_LANDING
    with contextlib.suppress(OSError):
        if landing:
            marker.parent.mkdir(parents=True, exist_ok=True)
            marker.touch()
        else:
            marker.unlink()


def _in_turn(folder: Path) -> list[Path]:
    """The live tickets in the order they get the lock: landings first, then the rest as they
    came, except that right after a landing the first of the rest goes before the landings."""
    live = _live_tickets(folder)
    if (folder / LAST_LANDING).exists() and live and live[0].name.startswith("0-"):
        other = next((t for t in live if not t.name.startswith("0-")), None)
        if other is not None:
            live.remove(other)
            live.insert(0, other)
    return live


def _first(ticket: "_Ticket | None") -> bool:
    if ticket is None:
        return True  # Couldn't join the queue: wait as before.
    live = _in_turn(ticket.path.parent)
    return not live or live[0] == ticket.path


def waiting(path: Path | None = None, kind: str = "build") -> list[dict]:
    """Who waits for the lock, first in line first."""
    out = []
    for ticket in _in_turn(queue_dir(path or lock_path(kind))):
        try:
            record = json.loads(ticket.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            record = {}
        out.append(record if isinstance(record, dict) else {})
    return out


def landing_of(root: Path) -> dict | None:
    """The holder's record, if a landing on `root`'s main is in progress and it isn't this process
    or one of its children."""
    record = holder()
    if record and record.get("landing") == str(root.resolve()) and not mine(record):
        return record
    return None


def wait_for_landing(root: Path, timeout: float | None = None, poll: float = POLL_SECONDS,
                     say=print) -> None:
    """Return once no landing on `root` is in progress, so that a commit can't break one."""
    deadline = None if timeout is None else time.monotonic() + timeout
    said = False
    while (record := landing_of(root)) is not None:
        if not said:
            say(f"A landing is running on main of {root}, so waiting before committing: "
                f"{describe(record)}.")
            said = True
        if deadline is not None and time.monotonic() >= deadline:
            raise SlotTimeout(f"A landing is still running: {describe(record)}.")
        time.sleep(poll)


def available_gb() -> float | None:
    """The memory the machine could give a new process without swapping, in GB, or None where it
    can't be told. On macOS, the free, inactive and speculative pages of `vm_stat`, which is the
    figure the measurements of 2 December 2026 used. On Linux, `MemAvailable`."""
    import re
    import subprocess
    try:
        if sys.platform == "darwin":
            text = subprocess.run(["vm_stat"], capture_output=True, text=True, timeout=10).stdout
            page = int(re.search(r"page size of (\d+) bytes", text).group(1))
            pages = sum(int(re.search(name + r":\s+(\d+)", text).group(1))
                        for name in ("Pages free", "Pages inactive", "Pages speculative"))
            return pages * page / 2**30
        for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 2**20
    except (OSError, ValueError, AttributeError, subprocess.SubprocessError):
        pass
    return None
