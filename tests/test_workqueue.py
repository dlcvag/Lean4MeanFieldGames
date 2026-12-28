"""Tests of the work queue and its scheduler (`tools/workqueue.py`, `mfg.py queue` and `run`).

Nothing here builds Lean or starts Codex. The queue's folder is a temporary one (`MFG_QUEUE_DIR`),
`mfg.py` is replaced by a fake script that records its arguments, a "Codex run" is a sleeping
Python process, and the machine's limits (dispatch log, budget, build slot, landing) are fakes.
The `refresh-branch` merges run on temporary Git repositories.
"""
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import workqueue  # noqa: E402

FAKE_MFG = r'''
import json, os, subprocess, sys, time
from datetime import datetime, timezone
here = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]
with open(os.path.join(here, "calls.jsonl"), "a") as out:
    out.write(json.dumps({"args": args, "cwd": os.getcwd()}) + "\n")
command = args[0]
settings = {}
path = os.path.join(here, "settings.json")
if os.path.exists(path):
    settings = json.load(open(path))
time.sleep(settings.get("sleep", {}).get(command, 0))
if command in ("dispatch-audit", "dispatch") and not settings.get("no_run"):
    codex = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(%s)" % settings.get("codex", 0.5)],
                             start_new_session=True)
    task = "AUDIT" if command == "dispatch-audit" else args[1]
    entry = {"time": datetime.now(timezone.utc).isoformat(timespec="seconds"), "task": task,
             "pid": codex.pid, "log": "codex.log"}
    if task == "AUDIT":  # As `dispatch-audit`: the run's name and its notes.
        notes, skip = [], False
        for arg in args[1:]:
            if not skip and not arg.startswith("--"):
                notes.append(arg)
            skip = arg in ("--model", "--effort")
        entry.update(log="AUDIT-L%d.log" % codex.pid, fingerprints={note: "f" for note in notes})
        if not os.path.exists("old-tools"):  # A folder whose tools are from before runs had names.
            entry.update(run="R%d" % codex.pid)
    with open(os.path.join(here, "dispatch.jsonl"), "a") as log:
        log.write(json.dumps(entry) + "\n")
print("fake", " ".join(args))
print(settings.get("print", {}).get(command, ""))
sys.exit(settings.get("exit", {}).get(command, 0))
'''


def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    # A zombie is dead for our purposes.
    out = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True).stdout
    return bool(out.strip()) and not out.strip().startswith("Z")


class Fakes:
    """The machine as the scheduler sees it, every part adjustable."""

    def __init__(self, folder: Path):
        self.folder = folder
        self.budget = ""
        self.budget_limit = None  # A number: the runs on record are counted against it.
        self.slot = None
        self.landing_record = None
        self.codex = []
        self.extra_dispatches = []
        self.codex_pids = None  # None: every live process counts as a Codex run.
        self.landing_elsewhere = False
        self.audited = set()  # Branches that bring audit records of their own.

    def dispatches(self):
        path = self.folder / "dispatch.jsonl"
        lines = path.read_text().splitlines() if path.exists() else []
        return [json.loads(line) for line in lines if line] + self.extra_dispatches

    def budget_refusal(self):
        used = len(self.dispatches())
        if self.budget_limit is not None and used >= self.budget_limit:
            return f"today's budget is used: {used} of {self.budget_limit} runs."
        return self.budget

    def machine(self):
        return workqueue.Machine(
            mfg_argv=lambda folder: [sys.executable, str(self.folder / "fake_mfg.py")],
            dispatches=self.dispatches, is_alive=alive, budget_refusal=self.budget_refusal,
            slot_holder=lambda: self.slot, landing=lambda folder: self.landing_record,
            codex_processes=lambda own: self.codex,
            is_codex=lambda pid: self.codex_pids is None or pid in self.codex_pids,
            landing_waiting=lambda: self.landing_elsewhere,
            named_runs=lambda folder: not (folder / "old-tools").exists(),
            carries_audits=lambda folder, branch: branch in self.audited)


class QueueCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.qdir = self.root / "queue"
        patch = mock.patch.dict(os.environ, {workqueue.DIR_VARIABLE: str(self.qdir)})
        patch.start()
        self.addCleanup(patch.stop)
        (self.root / "fake_mfg.py").write_text(FAKE_MFG)
        self.fakes = Fakes(self.root)
        self.said = []
        self.scheduler = self.new_scheduler()
        self.addCleanup(self.stop_everything)

    def new_scheduler(self):
        return workqueue.Scheduler(self.fakes.machine(), self.qdir, say=self.said.append)

    def stop_everything(self):
        for entry in self.fakes.dispatches():
            if alive(entry["pid"]) and entry["pid"] != os.getpid():
                os.kill(entry["pid"], signal.SIGKILL)
        for job in workqueue.read_state(self.qdir)["jobs"]:
            if job.get("proc") and workqueue.lock_held(job["proc"]["lock"]):
                workqueue._kill_group(job["proc"]["pid"])
        for child in self.scheduler.children:
            child.wait(timeout=10)

    def settings(self, **values):
        (self.root / "settings.json").write_text(json.dumps(values))

    def add(self, kind, args, after=(), **options):
        return workqueue.add(kind, args, self.root, list(after), qdir=self.qdir, **options)["id"]

    def job(self, job_id):
        return workqueue.find(workqueue.read_state(self.qdir), job_id)

    def calls(self):
        path = self.root / "calls.jsonl"
        return [json.loads(line)["args"] for line in path.read_text().splitlines()] if path.exists() else []

    def drain(self, done, scheduler=None, timeout=15.0):
        scheduler = scheduler or self.scheduler
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            scheduler.step()
            if done():
                return
            time.sleep(0.05)
        self.fail(f"timed out; state: {json.dumps(workqueue.read_state(self.qdir), indent=1)}")

    def finished(self, *ids):
        return lambda: all(self.job(i)["state"] in workqueue.FINISHED for i in ids)

    def collected(self, job_id):
        """The `audit-collect` call of an audit job: its own run, by name."""
        return ["audit-collect", "--run", self.job(job_id)["codex"]["run"]]

    def run_notes(self, job_id):
        """The notes of the run an audit job took for its own, from the dispatch log."""
        named = self.job(job_id)["codex"]["run"]
        return [sorted(e["fingerprints"]) for e in self.fakes.dispatches() if e.get("run") == named]


class StateTests(QueueCase):
    def test_jobs_are_numbered_logged_and_shown(self):
        first = self.add("land", {"branches": ["proof/a"]})
        second = self.add("codex-audit", {"notes": ["N1", "N2"]}, after=[first], effort="low")
        self.assertEqual((first, second), ("q1", "q2"))
        self.assertEqual(self.job(second)["after"], ["q1"])
        self.assertEqual([e["event"] for e in workqueue.events(self.qdir)], ["added", "added"])
        lines = workqueue.show_lines(workqueue.summary(self.qdir))
        self.assertIn("Scheduler: not running", lines[0])
        self.assertTrue(any("q2 codex-audit N1 N2, effort low: waiting" in line for line in lines))

    def test_unknown_kinds_and_dependencies_are_refused(self):
        with self.assertRaises(ValueError):
            self.add("compile", {})
        with self.assertRaises(ValueError):
            self.add("land", {"tasks": ["T"]}, after=["q9"])
        self.assertEqual(workqueue.read_state(self.qdir)["jobs"], [])

    def test_cancel_and_retry(self):
        job = self.add("delegate", {"task": "T"})
        self.assertIn("Cancelled q1", workqueue.cancel(job, self.qdir))
        self.assertEqual(self.job(job)["state"], "cancelled")
        with self.assertRaises(ValueError):
            workqueue.cancel(job, self.qdir)
        workqueue.retry(job, self.qdir)
        self.assertEqual(self.job(job)["state"], "waiting")
        with self.assertRaises(ValueError):
            workqueue.retry(job, self.qdir)

    def test_cancel_dismisses_a_failed_job_and_keeps_why_it_failed(self):
        job = self.add("delegate", {"task": "T"})
        with workqueue.locked(self.qdir) as data:
            workqueue.find(data, job).update(state="failed", reason="the gate refused it")
        self.assertIn("Dismissed q1", workqueue.cancel(job, self.qdir))
        self.assertEqual(self.job(job)["state"], "cancelled")
        self.assertIn("the gate refused it", self.job(job)["reason"])
        workqueue.retry(job, self.qdir)  # It can still be queued again.
        self.assertEqual(self.job(job)["state"], "waiting")


class ExternalAuditTests(QueueCase):
    """An external-audit job: the scheduler runs nothing for it and closes it once every note is
    recorded, and `next_external` works through it."""

    def external(self, notes, after=(), system="antigravity"):
        return self.add("external-audit", {"notes": list(notes), "system": system,
                                           "branch": "proof/x"}, after=after)

    def record(self, note, kind="agent", system="antigravity", date=None):
        path = self.root / "reviews" / f"{note}.json"
        path.parent.mkdir(exist_ok=True)
        entries = json.loads(path.read_text()) if path.exists() else []
        entries.append({"kind": kind, "system": system, "family": "google", "fingerprint": "f",
                        "comparison": f"reviews/{note}.{system}.comparison.md",
                        "date": date or workqueue.now()})
        path.write_text(json.dumps(entries))

    def test_add_show_and_cancel(self):
        job = self.external(["N1", "N2"])
        self.assertEqual(self.job(job)["state"], "waiting")
        lines = workqueue.show_lines(workqueue.summary(self.qdir))
        self.assertIn("q1 external-audit N1 N2, by antigravity, on proof/x: waiting (waiting for "
                      "antigravity: 0 of 2 notes recorded)", lines)
        self.assertIn("Cancelled q1", workqueue.cancel(job, self.qdir))
        self.assertEqual(self.job(job)["state"], "cancelled")
        self.assertIsNone(workqueue.next_external("antigravity", self.qdir))
        with self.assertRaises(ValueError):
            self.add("external-audit", {"notes": ["N"], "system": "antigravity"})  # No branch.

    def test_the_scheduler_never_runs_it(self):
        job = self.external(["N1"])
        land = self.add("land", {"branches": ["proof/x"]}, after=[job])
        for _ in range(3):
            self.scheduler.step()
        self.assertEqual(self.calls(), [])
        self.assertEqual(self.job(job)["state"], "waiting")
        self.assertEqual(self.job(land)["waiting_for"], "waits for q1")

    def test_recorded_means_an_audit_or_objection_by_the_system_since_the_job(self):
        job = self.job(self.external(["N1"]))
        self.assertFalse(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"]))
        self.record("N1", date="2020-01-01T00:00:00+00:00")  # Before the job was queued.
        self.record("N1", system="codex")
        self.record("N1", kind="human")
        self.assertFalse(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"]))
        self.record("N1", kind="objection")
        self.assertTrue(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"]))
        (self.root / "reviews" / "N2.json").write_text("not JSON")
        self.assertFalse(workqueue.recorded_by(self.root, "N2", "antigravity", job["created"]))

    def test_an_objection_to_a_note_changed_since_doesnt_count(self):
        """The fix of 16 December 2026 to four notes' Fidelity sections left their fingerprints."""
        note = self.root / "vault" / "AnalysisBase" / "Convex" / "N1.md"
        note.parent.mkdir(parents=True)
        note.write_text("## Statement\n\nTrue.\n")
        for args in (["init", "-q", "-b", "main"], ["add", "-A"],
                     ["-c", "user.name=T", "-c", "user.email=t@example.com",
                      "commit", "-q", "-m", "note"]):
            subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)
        commit = subprocess.run(["git", "-C", str(self.root), "rev-parse", "HEAD"], check=True,
                                capture_output=True, text=True).stdout.strip()
        job = self.job(self.external(["N1"]))
        self.record("N1", kind="objection", date="2020-01-01T00:00:00+00:00")
        entries = json.loads((self.root / "reviews" / "N1.json").read_text())
        entries[-1]["reviewed_commit"] = commit
        (self.root / "reviews" / "N1.json").write_text(json.dumps(entries))
        self.assertTrue(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"], "f"))
        self.assertFalse(workqueue.objection_answered(self.root, "N1", "google", "f"))
        note.write_text("## Statement\n\nTrue.\n\n## Fidelity\n\nA project lemma.\n")
        self.assertFalse(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"], "f"))
        self.assertTrue(workqueue.objection_answered(self.root, "N1", "google", "f"))
        self.assertFalse(workqueue.objection_answered(self.root, "N1", "openai", "f"))
        self.record("N1")  # Antigravity audits it again.
        self.assertTrue(workqueue.recorded_by(self.root, "N1", "antigravity", job["created"], "f"))

    def test_jobs_are_offered_by_priority_then_in_the_order_added(self):
        first = self.external(["N1"])
        second = self.external(["N2"])
        third = self.external(["N3"])
        workqueue.prioritize(third, 10, self.qdir)
        self.assertEqual(workqueue.next_external("antigravity", self.qdir)[1], "N3")
        self.record("N3")
        self.assertEqual(workqueue.next_external("antigravity", self.qdir)[1], "N1")
        self.record("N1")
        self.assertEqual(workqueue.next_external("antigravity", self.qdir)[1], "N2")
        self.assertEqual({self.job(j)["state"] for j in (first, third)}, {"done"})
        self.assertEqual(self.job(second)["state"], "running")

    def test_notes_are_offered_in_order_and_the_job_releases_a_landing(self):
        job = self.external(["N1", "N2"])
        land = self.add("land", {"branches": ["proof/x"]}, after=[job])
        offered, note, recorded = workqueue.next_external("antigravity", self.qdir)
        self.assertEqual((offered["id"], note, recorded), (job, "N1", []))
        self.assertEqual(self.job(job)["state"], "running")
        self.assertIsNone(workqueue.next_external("codex", self.qdir))
        self.record("N1")
        self.assertEqual(workqueue.next_external("antigravity", self.qdir)[1:], ("N2", ["N1"]))
        self.assertIn("1 of 2 notes recorded", workqueue.summary(self.qdir)["jobs"][0]["waiting_for"])
        self.record("N2", kind="objection")
        self.assertIsNone(workqueue.next_external("antigravity", self.qdir))
        self.assertEqual(self.job(job)["state"], "done")
        self.drain(self.finished(land))
        self.assertEqual(self.job(land)["state"], "done")
        self.assertEqual(self.calls(), [["land", "--branch", "proof/x"]])

    def test_the_scheduler_closes_a_finished_job_behind_an_unfinished_one(self):
        open_job = self.external(["N1"])
        finished = self.external(["N2"])
        land = self.add("land", {"branches": ["proof/x"]}, after=[finished])
        self.record("N2")
        self.scheduler.step()
        self.assertEqual(self.job(finished)["state"], "done")
        self.assertEqual(self.job(open_job)["state"], "waiting")
        self.drain(self.finished(land))
        self.assertEqual(self.job(land)["state"], "done")

    def test_audit_next_closes_finished_jobs_behind_the_one_it_offers(self):
        open_job = self.external(["N1"])
        finished = self.external(["N2"])
        self.record("N2")
        offered, note, _ = workqueue.next_external("antigravity", self.qdir)
        self.assertEqual((offered["id"], note), (open_job, "N1"))
        self.assertEqual(self.job(finished)["state"], "done")

    def test_a_job_whose_after_isnt_done_is_skipped(self):
        first = self.add("delegate", {"task": "T"})
        blocked = self.external(["N1"], after=[first])
        free = self.external(["N2"])
        offered, note, _ = workqueue.next_external("antigravity", self.qdir)
        self.assertEqual((offered["id"], note), (free, "N2"))
        self.assertEqual(workqueue.summary(self.qdir)["jobs"][1]["waiting_for"], "waits for q1")
        self.drain(self.finished(first))
        self.record("N2")
        offered, note, _ = workqueue.next_external("antigravity", self.qdir)
        self.assertEqual((offered["id"], note), (blocked, "N1"))  # The earliest job comes first.
        self.record("N1")
        self.assertIsNone(workqueue.next_external("antigravity", self.qdir))
        self.assertEqual([self.job(blocked)["state"], self.job(free)["state"]], ["done", "done"])


class RunTests(QueueCase):
    def test_a_landing_runs_its_command_and_finishes(self):
        job = self.add("land", {"branches": ["proof/a", "proof/b"]})
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.calls(), [["land", "--branch", "proof/a", "--branch", "proof/b"]])
        log = Path(self.job(job)["history"][0]["log"]).read_text()
        self.assertIn("fake land --branch proof/a", log)
        kinds = [e["event"] for e in workqueue.events(self.qdir)]
        self.assertEqual(kinds, ["added", "running", "step-started", "step-ended", "done"])

    def test_a_failing_command_fails_the_job_with_its_log(self):
        self.settings(exit={"delegate": 3})
        job = self.add("delegate", {"task": "T"})
        self.drain(self.finished(job))
        record = self.job(job)
        self.assertEqual(record["state"], "failed")
        self.assertIn("delegate exited with 3", record["reason"])

    def test_dependencies_wait_and_a_failure_holds_them(self):
        self.settings(exit={"land": 1})
        first = self.add("land", {"tasks": ["A"]})
        second = self.add("land", {"tasks": ["B"]}, after=[first])
        self.drain(self.finished(first))
        self.scheduler.step()
        self.assertEqual(self.job(second)["state"], "waiting")
        self.assertIn("q1, which failed", self.job(second)["waiting_for"])
        self.settings()
        workqueue.retry(first, self.qdir)
        self.drain(self.finished(first, second))
        self.assertEqual([self.job(first)["state"], self.job(second)["state"]], ["done", "done"])
        self.assertEqual(self.calls(), [["land", "A"], ["land", "A"], ["land", "B"]])

    def test_a_job_whose_folder_is_gone_fails_and_the_others_run(self):
        gone = self.root / "landed-worktree"
        gone.mkdir()
        (gone / "fake_mfg.py").write_text(FAKE_MFG)
        first = workqueue.add("delegate", {"task": "A"}, gone, [], qdir=self.qdir)["id"]
        second = self.add("delegate", {"task": "B"})
        shutil.rmtree(gone)
        self.drain(self.finished(first, second))
        self.assertEqual(self.job(first)["state"], "failed")
        self.assertIn("no longer exists", self.job(first)["reason"])
        self.assertEqual(self.job(second)["state"], "done")
        self.assertEqual(self.calls(), [["delegate", "B"]])

    def test_a_cancelled_dependency_fails_what_waits_on_it(self):
        first = self.add("delegate", {"task": "A"})
        second = self.add("delegate", {"task": "B"}, after=[first])
        workqueue.cancel(first, self.qdir)
        self.scheduler.step()
        self.assertEqual(self.job(second)["state"], "failed")
        self.assertIn("q1 was cancelled", self.job(second)["reason"])

    def test_a_recorded_objection_finishes_the_audit_but_another_failure_does_not(self):
        self.settings(exit={"audit-collect": 1},
                      print={"audit-collect": "N1: recorded audit.\nN2: recorded objection."})
        job = self.add("codex-audit", {"notes": ["N1", "N2"]})
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertIn("objections recorded", self.job(job)["reason"])
        self.settings(exit={"audit-collect": 1}, print={"audit-collect": "N1: no comparison from this run."})
        other = self.add("codex-audit", {"notes": ["N1"]})
        self.drain(self.finished(other))
        self.assertEqual(self.job(other)["state"], "failed")

    def test_codex_audit_dispatches_waits_and_collects(self):
        self.settings(codex=0.6)
        job = self.add("codex-audit", {"notes": ["N1", "N2"], "second_opinion": True},
                       effort="low", model="m1")
        other = self.add("codex-audit", {"notes": ["N3", "N2"]})
        self.drain(lambda: self.job(job)["step"] == 1)
        self.assertEqual(self.job(job)["state"], "running")
        self.scheduler.step()
        self.assertEqual(self.job(other)["waiting_for"], "q1 is auditing N2")
        self.assertTrue(alive(self.job(job)["codex"]["pid"]))
        self.drain(self.finished(job, other))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.calls()[:2], [
            ["dispatch-audit", "N1", "N2", "--model", "m1", "--effort", "low", "--second-opinion"],
            self.collected(job)])
        self.assertEqual(self.calls()[2:], [["dispatch-audit", "N3", "N2"], self.collected(other)])
        self.assertEqual(self.run_notes(job), [["N1", "N2"]])

    def test_two_audit_jobs_run_together_and_each_collects_its_own_run(self):
        self.settings(codex=1.0)
        first = self.add("codex-audit", {"notes": ["N1", "N2"]})
        second = self.add("codex-audit", {"notes": ["N3"]}, effort="low")
        third = self.add("codex-audit", {"notes": ["N4"]})
        self.scheduler.step()
        self.assertEqual(self.job(first)["state"], "running")
        self.assertEqual(self.job(second)["waiting_for"], "q1 is starting its audit run")
        self.drain(lambda: self.job(first)["step"] == 1 and self.job(second)["step"] == 1)
        runs = [self.job(j)["codex"] for j in (first, second)]
        self.assertTrue(alive(runs[0]["pid"]) and alive(runs[1]["pid"]), "the two runs are live together")
        self.assertNotEqual(runs[0]["run"], runs[1]["run"])
        self.scheduler.step()
        self.assertEqual(self.job(third)["state"], "waiting")
        self.assertEqual(self.job(third)["waiting_for"], "2 Codex audit jobs of the queue are running")
        self.assertIn("(2 Codex audit jobs of the queue are running)",
                      "\n".join(workqueue.show_lines(workqueue.summary(self.qdir))))
        self.drain(self.finished(first, second, third))
        self.assertEqual({self.job(j)["state"] for j in (first, second, third)}, {"done"})
        self.assertEqual([self.run_notes(j) for j in (first, second, third)],
                         [[["N1", "N2"]], [["N3"]], [["N4"]]])
        for job in (first, second, third):
            self.assertEqual(self.calls().count(self.collected(job)), 1)
        self.assertEqual(sum(call[0] == "audit-collect" for call in self.calls()), 3)

    def old_folder(self):
        """A worktree that hasn't merged main: its `dispatch-audit` names no run, and its
        `audit-collect` takes no `--run`."""
        folder = self.root / "old"
        folder.mkdir(exist_ok=True)
        (folder / "old-tools").write_text("")
        return folder

    def test_a_job_of_a_folder_with_old_tools_runs_alone_and_collects_the_latest_run(self):
        self.settings(codex=0.6)
        old = workqueue.add("codex-audit", {"notes": ["N1"]}, self.old_folder(), qdir=self.qdir)["id"]
        new = self.add("codex-audit", {"notes": ["N2"]})
        self.scheduler.step()
        self.assertEqual(self.job(old)["state"], "running")
        waits = "q1 runs with tools from before audit runs had names, so no other audit job runs"
        self.assertIn(waits, self.job(new)["waiting_for"])
        self.drain(lambda: self.job(old)["step"] == 1)
        self.assertNotIn("run", self.job(old)["codex"])
        self.scheduler.step()
        self.assertEqual(self.job(new)["state"], "waiting")
        self.assertIn(waits, self.job(new)["waiting_for"])
        self.drain(self.finished(old))
        self.assertEqual(self.job(old)["state"], "done")
        self.assertEqual(self.calls()[:2], [["dispatch-audit", "N1"], ["audit-collect"]])
        self.drain(self.finished(new))
        self.assertEqual(self.calls()[2:], [["dispatch-audit", "N2"], self.collected(new)])

    def test_a_job_of_a_folder_with_old_tools_waits_for_every_other_audit_job(self):
        self.settings(codex=0.6)
        new = self.add("codex-audit", {"notes": ["N1"]})
        old = workqueue.add("codex-audit", {"notes": ["N2"]}, self.old_folder(), qdir=self.qdir)["id"]
        other = self.add("codex-audit", {"notes": ["N3"]})
        self.drain(lambda: self.job(new)["step"] == 1 and self.job(other)["step"] == 1)
        self.assertEqual(self.job(old)["state"], "waiting")
        self.assertIn("tools from before audit runs had names, so it runs with no other",
                      self.job(old)["waiting_for"])
        self.drain(lambda: self.job(old)["state"] == "running")
        self.assertEqual({self.job(new)["state"], self.job(other)["state"]}, {"done"})
        last = self.add("codex-audit", {"notes": ["N4"]})
        self.scheduler.step()
        self.assertEqual(self.job(last)["state"], "waiting")
        self.assertIn("q2 runs with tools from before", self.job(last)["waiting_for"])
        self.drain(self.finished(old, last))
        collects = [call for call in self.calls() if call[0] == "audit-collect"]
        self.assertEqual(collects[2:], [["audit-collect"], self.collected(last)])
        self.assertEqual(sorted(collects[:2]), sorted([self.collected(new), self.collected(other)]))

    def test_a_folders_tools_say_whether_they_name_audit_runs(self):
        self.assertTrue(workqueue.names_audit_runs(TOOLS.parent))
        (self.root / "tools").mkdir()
        (self.root / "tools" / "mfg.py").write_text("def audit_collect(root): ...\n")
        self.assertFalse(workqueue.names_audit_runs(self.root))
        self.assertFalse(workqueue.names_audit_runs(self.root / "nowhere"))

    def test_an_audit_and_a_dispatch_never_overlap(self):
        self.settings(codex=0.6)
        audit = self.add("codex-audit", {"notes": ["N1"]})
        dispatch = self.add("dispatch", {"task": "T"})
        self.drain(lambda: self.job(audit)["step"] == 1)
        self.scheduler.step()
        self.assertEqual(self.job(dispatch)["state"], "waiting")
        self.assertEqual(self.job(dispatch)["waiting_for"], "another Codex job of the queue is running")
        self.drain(lambda: self.job(dispatch)["state"] == "running")
        self.assertEqual(self.job(audit)["state"], "done")
        later = self.add("codex-audit", {"notes": ["N2"]})
        self.scheduler.step()
        self.assertEqual(self.job(later)["state"], "waiting")
        self.assertEqual(self.job(later)["waiting_for"], "another Codex job of the queue is running")
        self.drain(self.finished(dispatch, later))
        started = {e["job"]: e["time"] for e in workqueue.events(self.qdir) if e["event"] == "running"}
        ended = {e["job"]: e["time"] for e in workqueue.events(self.qdir) if e["event"] == "done"}
        self.assertLessEqual(ended[audit], started[dispatch])
        self.assertLessEqual(ended[dispatch], started[later])
        self.assertEqual([call[0] for call in self.calls()], [
            "dispatch-audit", "audit-collect", "dispatch", "dispatch-audit", "audit-collect"])

    def test_two_audits_starting_together_cant_overspend_the_budget(self):
        self.settings(codex=0.2, sleep={"dispatch-audit": 0.4})
        self.fakes.budget_limit = 1
        first = self.add("codex-audit", {"notes": ["N1"]})
        second = self.add("codex-audit", {"notes": ["N2"]})
        self.scheduler.step()
        # The first job's run isn't on record yet, so the budget alone would let the second start.
        self.assertEqual(self.fakes.budget_refusal(), "")
        self.assertEqual(self.job(first)["state"], "running")
        self.assertEqual(self.job(second)["waiting_for"], "q1 is starting its audit run")
        self.drain(self.finished(first))
        self.scheduler.step()
        self.assertEqual(self.job(second)["state"], "waiting")
        self.assertEqual(self.job(second)["waiting_for"],
                         "the Codex budget: today's budget is used: 1 of 1 runs.")
        self.assertEqual([call[0] for call in self.calls()], ["dispatch-audit", "audit-collect"])
        self.fakes.budget_limit = 2
        self.drain(self.finished(second))
        self.assertEqual(self.job(second)["state"], "done")
        self.assertEqual(len(self.fakes.dispatches()), 2)

    def test_dispatch_waits_for_its_run_then_commits_the_worker(self):
        self.settings(codex=0.3)
        job = self.add("dispatch", {"task": "T", "commit_worker": True}, effort="medium")
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.calls(), [["dispatch", "T", "--effort", "medium"], ["commit-worker", "T"]])

    def test_a_dispatch_that_starts_no_run_is_done(self):
        self.settings(no_run=True)
        job = self.add("dispatch", {"task": "T", "commit_worker": True})
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertIn("no Codex run was started", self.job(job)["reason"])
        self.assertEqual(self.calls(), [["dispatch", "T"]])

    def test_a_landing_waiting_elsewhere_holds_a_queued_landing(self):
        self.fakes.landing_elsewhere = True
        land = self.add("land", {"tasks": ["A"]})
        self.scheduler.step()
        self.assertEqual(self.job(land)["state"], "waiting")
        self.assertIn("another landing is running or waiting", self.job(land)["waiting_for"])
        self.fakes.landing_elsewhere = False
        self.drain(self.finished(land))
        self.assertEqual(self.job(land)["state"], "done")

    def test_a_reused_process_number_is_not_an_outside_codex_run(self):
        # A run recorded long ago, whose process number now belongs to another live process.
        self.fakes.extra_dispatches = [{"time": "2026-11-20T00:00:00+00:00", "task": "OLD",
                                        "pid": os.getpid()}]
        self.fakes.codex_pids = set()
        audit = self.add("codex-audit", {"notes": ["N"]})
        self.scheduler.step()
        self.assertNotIn("outside the queue", self.job(audit).get("waiting_for", ""))
        self.assertEqual(self.job(audit)["state"], "running")

    def test_codex_started_outside_the_queue_or_no_budget_holds_codex_jobs_only(self):
        self.fakes.extra_dispatches = [{"time": "2026-12-01T00:00:00+00:00", "task": "X",
                                        "pid": os.getpid()}]
        audit = self.add("codex-audit", {"notes": ["N"]})
        land = self.add("land", {"tasks": ["A"]})
        self.drain(self.finished(land))
        self.assertEqual(self.job(audit)["state"], "waiting")
        self.assertIn("outside the queue is live", self.job(audit)["waiting_for"])
        self.fakes.extra_dispatches = []
        self.fakes.codex = ["codex exec -C somewhere"]
        self.scheduler.step()
        self.assertIn("Codex process is running outside", self.job(audit)["waiting_for"])
        self.fakes.codex = []
        self.fakes.budget = "today's budget is used: 3 of 3 runs.\nmore"
        self.scheduler.step()
        self.assertEqual(self.job(audit)["state"], "waiting")
        self.assertEqual(self.job(audit)["waiting_for"],
                         "the Codex budget: today's budget is used: 3 of 3 runs.")
        self.fakes.budget = ""
        self.drain(self.finished(audit))
        self.assertEqual(self.job(audit)["state"], "done")

    def test_a_landing_starts_while_the_slot_is_held_to_wait_in_its_line(self):
        self.fakes.slot = {"purpose": "someone's build"}
        land = self.add("land", {"tasks": ["A"]})
        self.scheduler.step()
        self.assertEqual(self.job(land)["state"], "running")

    def test_a_landing_holds_what_needs_main(self):
        self.fakes.landing_record = {"pid": 42}
        land = self.add("land", {"tasks": ["A"]})
        delegate = self.add("delegate", {"task": "T"})
        audit = self.add("codex-audit", {"notes": ["N"]})
        self.drain(lambda: self.job(audit)["step"] == 2)  # Dispatched, and its run has ended.
        self.scheduler.step()
        for job in (land, delegate, audit):
            self.assertIn("a landing holds main (process 42)", self.job(job)["waiting_for"])
        self.assertEqual(self.calls(), [["dispatch-audit", "N"]])
        self.fakes.landing_record = None
        self.drain(self.finished(land, delegate, audit))
        self.assertEqual({self.job(j)["state"] for j in (land, delegate, audit)}, {"done"})

    def test_a_landing_that_waits_for_the_slot_holds_nothing_on_main(self):
        self.settings(sleep={"land": 0.5})
        land = self.add("land", {"tasks": ["A"]})
        self.scheduler.step()
        self.assertEqual(self.job(land)["state"], "running")
        delegate = self.add("delegate", {"task": "T"})
        self.scheduler.step()  # The landing has no slot yet, so main is free to commit on.
        self.assertEqual(self.job(delegate)["state"], "running")
        self.drain(self.finished(land, delegate))

    def test_a_running_landing_holds_main_against_the_queues_other_jobs(self):
        self.settings(sleep={"land": 0.5})
        land = self.add("land", {"tasks": ["A"]})
        self.scheduler.step()
        self.fakes.landing_record = {"pid": 42}  # It has the slot now.
        delegate = self.add("delegate", {"task": "T"})
        self.scheduler.step()
        self.assertEqual(self.job(delegate)["state"], "waiting")
        self.fakes.landing_record = None
        self.drain(self.finished(land, delegate))

    def test_two_landings_never_run_together(self):
        self.settings(sleep={"land": 0.5})
        first = self.add("land", {"tasks": ["A"]})
        second = self.add("land", {"tasks": ["B"]})
        self.scheduler.step()
        self.assertEqual(self.job(first)["state"], "running")
        self.assertEqual(self.job(second)["state"], "waiting")
        self.assertIn("another queued landing is running", self.job(second)["waiting_for"])
        self.drain(self.finished(first, second))

    def test_steps_on_one_branch_never_run_together(self):
        folder = self.root
        refresh = workqueue.add("refresh-branch", {"branch": "proof/a"}, folder, qdir=self.qdir)
        land = self.add("land", {"branches": ["proof/a"]})
        with mock.patch.object(workqueue, "command_of",
                               return_value=[sys.executable, "-c", "import time; time.sleep(0.5)"]):
            self.scheduler.step()
        self.assertEqual(self.job(refresh["id"])["state"], "running")
        self.assertIn("works on proof/a", self.job(land)["waiting_for"])
        self.drain(self.finished(land, refresh["id"]))

    def test_a_later_run_doesnt_stop_a_job_collecting_its_own(self):
        self.settings(codex=0.2)
        job = self.add("codex-audit", {"notes": ["N"]})
        self.drain(lambda: self.job(job)["step"] == 1)
        self.fakes.extra_dispatches = [{"time": "2099-01-01T00:00:00+00:00", "task": "AUDIT",
                                        "pid": 999999, "run": "later", "fingerprints": {"M": "f"}}]
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.calls()[-1], self.collected(job))
        self.assertNotEqual(self.job(job)["codex"]["run"], "later")

    def test_a_job_from_before_runs_had_names_refuses_to_collect_another_run(self):
        self.settings(codex=0.2)
        job = self.add("codex-audit", {"notes": ["N"]})
        self.drain(lambda: self.job(job)["step"] == 1)
        with workqueue.locked(self.qdir) as data:
            del workqueue.find(data, job)["codex"]["run"]
        self.fakes.extra_dispatches = [{"time": "2099-01-01T00:00:00+00:00", "task": "AUDIT",
                                        "pid": 999999}]
        self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "failed")
        self.assertIn("another audit run", self.job(job)["reason"])
        self.assertFalse(any(call[0] == "audit-collect" for call in self.calls()))

    def test_the_queues_own_runs_arent_codex_processes_outside_it(self):
        listing = ("  10     1    10 codex exec -C /repo --sandbox workspace-write audit\n"
                   "  11    10    10 /opt/bin/codex exec -C /repo inner\n"
                   "  12    11    12 /opt/bin/codex exec -C /repo in its own group\n"
                   "  20     1    20 node /opt/bin/codex exec -C /elsewhere prove\n"
                   "  30     1    30 vim codex exec notes.md\n")
        self.assertEqual(workqueue.outside_codex(listing, {10}),
                         ["node /opt/bin/codex exec -C /elsewhere prove"])
        self.assertEqual(len(workqueue.outside_codex(listing, set())), 4)
        self.assertEqual(workqueue.outside_codex(listing, {10, 20}), [])

    def test_cancel_stops_a_running_command(self):
        self.settings(sleep={"land": 30})
        job = self.add("land", {"tasks": ["A"]})
        self.scheduler.step()
        proc = self.job(job)["proc"]
        self.drain(lambda: bool(self.calls()))  # The fake has started.
        self.assertIn("stopping its land command", workqueue.cancel(job, self.qdir))
        self.drain(lambda: not workqueue.lock_held(proc["lock"]))
        self.scheduler.step()
        self.assertEqual(self.job(job)["state"], "cancelled")


class FlowTests(QueueCase):
    """Landings of branches run together, a refusal that passes by itself is tried again, a failed
    job says why, and the scheduler stops for new tools."""

    def lands(self):
        return [call for call in self.calls() if call[0] == "land"]

    def test_ready_branch_landings_run_as_one_and_end_together(self):
        self.settings(sleep={"land": 0.3})
        first = self.add("land", {"branches": ["a"]})
        second = self.add("land", {"branches": ["b"]})
        third = self.add("land", {"branches": ["c"]})
        self.scheduler.step()
        self.assertEqual(self.job(second)["batched_into"], first)
        self.assertIn(f"lands together with {first}", "\n".join(
            workqueue.show_lines(workqueue.summary(self.qdir))))
        self.drain(self.finished(first, second, third))
        self.assertEqual(self.lands(), [["land", "--branch", "a", "--branch", "b", "--branch", "c"]])
        self.assertEqual({self.job(j)["state"] for j in (first, second, third)}, {"done"})
        self.assertIn(f"landed together with {first}", self.job(third)["reason"])

    def test_a_branch_that_brings_its_own_audits_lands_alone(self):
        """Its audits are of its own tree, which another branch in the same trial merge can change."""
        self.settings(sleep={"land": 0.2})
        self.fakes.audited = {"b"}
        first = self.add("land", {"branches": ["a"]})
        second = self.add("land", {"branches": ["b"]})
        third = self.add("land", {"branches": ["c"]})
        self.drain(self.finished(first, second, third))
        self.assertEqual(sorted(self.lands()), [["land", "--branch", "a", "--branch", "c"],
                                                ["land", "--branch", "b"]])

    def test_a_leader_that_brings_audits_takes_nobody_along(self):
        self.settings(sleep={"land": 0.2})
        self.fakes.audited = {"a"}
        first = self.add("land", {"branches": ["a"]})
        second = self.add("land", {"branches": ["b"]})
        self.scheduler.step()
        self.assertFalse(self.job(second).get("batched_into"))
        self.drain(self.finished(first, second))
        self.assertEqual(self.lands()[0], ["land", "--branch", "a"])

    def test_a_landing_of_tasks_and_one_that_still_waits_are_not_taken_along(self):
        self.settings(sleep={"land": 0.3})
        audit = self.add("codex-audit", {"notes": ["N"]})
        first = self.add("land", {"branches": ["a"]})
        tasks = self.add("land", {"tasks": ["T"]})
        later = self.add("land", {"branches": ["b"]}, after=[audit])
        self.drain(self.finished(first, tasks, later, audit))
        self.assertIn(["land", "--branch", "a"], self.lands())
        self.assertIn(["land", "T"], self.lands())
        self.assertIn(["land", "--branch", "b"], self.lands())

    def test_a_refused_batch_lands_each_alone_and_only_the_faulty_one_fails(self):
        self.settings(exit={"land": 1})
        first = self.add("land", {"branches": ["a"]})
        second = self.add("land", {"branches": ["b"]})
        self.drain(lambda: len(self.lands()) >= 1 and self.job(second)["state"] == "waiting")
        self.assertEqual(self.lands()[0], ["land", "--branch", "a", "--branch", "b"])
        self.assertNotEqual(self.job(first)["state"], "failed")  # It tries alone.
        self.assertTrue(self.job(first)["alone"])
        self.settings()
        self.drain(self.finished(first, second))
        self.assertEqual(self.lands()[1:], [["land", "--branch", "a"], ["land", "--branch", "b"]])
        self.assertEqual({self.job(j)["state"] for j in (first, second)}, {"done"})

    def test_a_job_taken_along_waits_again_if_its_leader_is_cancelled(self):
        self.settings(sleep={"land": 5})
        first = self.add("land", {"branches": ["a"]})
        second = self.add("land", {"branches": ["b"]})
        self.scheduler.step()
        workqueue.cancel(first, self.qdir)
        self.settings()
        self.drain(self.finished(second))
        self.assertEqual(self.job(second)["state"], "done")
        self.assertEqual(self.lands()[-1], ["land", "--branch", "b"])

    def test_a_refusal_that_passes_is_tried_again_and_then_fails(self):
        self.settings(exit={"land": workqueue.TRANSIENT_EXIT}, print={"land": "Refused: main is busy"})
        with mock.patch.object(workqueue, "TRANSIENT_DELAY_SECONDS", 1.0):
            job = self.add("land", {"tasks": ["T"]})
            self.drain(lambda: self.job(job).get("transient") == 1)
            self.assertEqual(self.job(job)["state"], "waiting")
            self.scheduler.step()
            self.assertIn("tries again after", self.job(job)["waiting_for"])
            self.assertEqual(len(self.lands()), 1)  # Not before its time.
            self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "failed")
        self.assertEqual(len(self.lands()), workqueue.TRANSIENT_TRIES + 1)
        self.assertIn("Refused: main is busy", self.job(job)["reason"])

    def test_a_refusal_that_passes_ends_well_once_it_has_passed(self):
        self.settings(exit={"land": workqueue.TRANSIENT_EXIT})
        with mock.patch.object(workqueue, "TRANSIENT_DELAY_SECONDS", 0.1):
            job = self.add("land", {"tasks": ["T"]})
            self.drain(lambda: self.job(job).get("transient") == 1)
            self.settings()
            self.drain(self.finished(job))
        self.assertEqual(self.job(job)["state"], "done")

    def test_a_failed_job_says_why_from_its_log(self):
        self.settings(exit={"delegate": 1}, print={"delegate": "- the packet names missing tasks"})
        job = self.add("delegate", {"task": "T"})
        self.drain(self.finished(job))
        self.assertIn("delegate exited with 1: the packet names missing tasks", self.job(job)["reason"])

    def test_the_scheduler_stops_when_the_tools_change_and_says_so(self):
        versions = iter([{"mfg.py": 1}, {"mfg.py": 1}, {"mfg.py": 2}])
        self.assertTrue(self.scheduler.loop(poll=0.01, snapshot=lambda: next(versions)))
        self.assertIn("starts again", self.said[-1])
        self.assertIsNone(workqueue.scheduler_holder(self.qdir))  # It let go, for the next one.
        self.assertFalse(self.new_scheduler().loop(once=True))

    def test_retrying_a_job_clears_what_held_it_back(self):
        self.settings(exit={"land": 1})
        job = self.add("land", {"tasks": ["T"]})
        self.drain(self.finished(job))
        workqueue.retry(job, self.qdir)
        self.assertEqual((self.job(job).get("transient"), self.job(job).get("not_before")), (0, ""))


class RestartTests(QueueCase):
    def test_only_one_scheduler_holds_the_queue(self):
        self.scheduler.acquire()
        self.addCleanup(self.scheduler.release)
        self.assertEqual(workqueue.scheduler_holder(self.qdir)["pid"], os.getpid())
        with self.assertRaises(workqueue.AlreadyRunning):
            self.new_scheduler().acquire()

    def test_a_restart_finds_running_finished_and_lost_steps(self):
        self.settings(sleep={"land": 0.8})
        running = self.add("land", {"tasks": ["A"]})
        finished = self.add("refresh-branch", {"branch": "b"})
        lost = self.add("refresh-branch", {"branch": "c"})
        real = workqueue.command_of

        def command(job, step, machine):
            if step != "refresh-branch":
                return real(job, step, machine)
            code = "print('quick')" if job["args"]["branch"] == "b" else "import time; time.sleep(30)"
            return [sys.executable, "-c", code]
        with mock.patch.object(workqueue, "command_of", side_effect=command):
            self.scheduler.step()
        states = workqueue.read_state(self.qdir)
        self.assertEqual({j["state"] for j in states["jobs"]}, {"running"})
        # The scheduler stops; meanwhile one step ends and one is killed outright.
        self.drain(lambda: Path(self.job(finished)["proc"]["exit"]).exists(), scheduler=mock.Mock())
        lost_proc = self.job(lost)["proc"]
        time.sleep(0.3)
        os.killpg(lost_proc["pid"], signal.SIGKILL)
        self.drain(lambda: not workqueue.lock_held(lost_proc["lock"]), scheduler=mock.Mock())
        restarted = self.new_scheduler()
        found = restarted.reconcile()
        self.assertEqual(found, ["q1: land still running",
                                 "q2: refresh-branch finished while no scheduler ran",
                                 "q3: refresh-branch ended with no exit status recorded, so it fails"])
        restarted.step()
        self.assertEqual(self.job(finished)["state"], "done")
        self.assertEqual(self.job(lost)["state"], "failed")
        self.assertIn("no exit status", self.job(lost)["reason"])
        self.assertEqual(self.job(running)["state"], "running")
        self.drain(self.finished(running), scheduler=restarted)
        self.assertEqual(self.job(running)["state"], "done")
        self.assertEqual(self.calls().count(["land", "A"]), 1)  # Never started twice.

    def test_a_codex_run_outlives_the_scheduler(self):
        self.settings(codex=0.8)
        job = self.add("codex-audit", {"notes": ["N"]})
        self.drain(lambda: self.job(job)["step"] == 1)
        restarted = self.new_scheduler()
        self.assertEqual(restarted.reconcile(), ["q1: codex still running"])
        self.drain(self.finished(job), scheduler=restarted)
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.calls(), [["dispatch-audit", "N"], self.collected(job)])

    def test_a_restart_mid_run_recovers_both_audit_jobs(self):
        self.settings(codex=1.0)
        first = self.add("codex-audit", {"notes": ["N1"]})
        second = self.add("codex-audit", {"notes": ["N2"]})
        self.drain(lambda: self.job(first)["step"] == 1 and self.job(second)["step"] == 1)
        runs = {j: self.job(j)["codex"]["run"] for j in (first, second)}
        restarted = self.new_scheduler()
        self.assertEqual(restarted.reconcile(), ["q1: codex still running", "q2: codex still running"])
        self.drain(self.finished(first, second), scheduler=restarted)
        self.assertEqual({self.job(j)["state"] for j in (first, second)}, {"done"})
        self.assertEqual({j: self.job(j)["codex"]["run"] for j in (first, second)}, runs)
        self.assertEqual([self.run_notes(first), self.run_notes(second)], [[["N1"]], [["N2"]]])
        self.assertEqual(sorted(self.calls()[2:]), sorted([self.collected(first), self.collected(second)]))

    def test_a_restart_while_a_run_starts_finds_the_jobs_own_run(self):
        self.settings(codex=0.3)
        job = self.add("codex-audit", {"notes": ["N1"]})
        self.scheduler.step()
        # The scheduler stops before it reads the run, and another run is on record by then.
        self.drain(lambda: Path(self.job(job)["proc"]["exit"]).exists(), scheduler=mock.Mock())
        self.fakes.extra_dispatches = [{"time": "2099-01-01T00:00:00+00:00", "task": "AUDIT",
                                        "pid": 999999, "run": "other", "fingerprints": {"Z": "f"}}]
        restarted = self.new_scheduler()
        self.assertEqual(restarted.reconcile(), ["q1: dispatch-audit finished while no scheduler ran"])
        self.drain(self.finished(job), scheduler=restarted)
        self.assertEqual(self.job(job)["state"], "done")
        self.assertEqual(self.run_notes(job), [["N1"]])
        self.assertEqual(self.calls()[-1], self.collected(job))

    def test_run_once_through_mfg(self):
        env = dict(os.environ)
        result = subprocess.run([sys.executable, str(TOOLS / "mfg.py"), "run", "--once"],
                                capture_output=True, text=True, env=env)
        self.assertEqual(result.returncode, 0, result.stderr)
        kinds = [e["event"] for e in workqueue.events(self.qdir)]
        self.assertEqual(kinds, ["scheduler-started", "scheduler-stopped"])
        self.scheduler.acquire()
        self.addCleanup(self.scheduler.release)
        result = subprocess.run([sys.executable, str(TOOLS / "mfg.py"), "run", "--once"],
                                capture_output=True, text=True, env=env)
        self.assertEqual(result.returncode, 1)
        self.assertIn("a scheduler is running", result.stderr)


class CommandTests(QueueCase):
    def mfg(self, *args):
        return subprocess.run([sys.executable, str(TOOLS / "mfg.py"), *args], capture_output=True,
                              text=True, env=dict(os.environ))

    def test_queue_add_show_cancel(self):
        result = self.mfg("queue", "add", "codex-audit", "N1", "--effort", "low")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Queued q1: codex-audit N1, effort low", result.stdout)
        self.assertIn("No scheduler is running", result.stdout)
        result = self.mfg("queue", "add", "land", "--branch", "proof/x", "--after", "q1")
        self.assertEqual(result.returncode, 0, result.stderr)
        shown = json.loads(self.mfg("queue", "show", "--json").stdout)
        self.assertEqual([j["id"] for j in shown["jobs"]], ["q1", "q2"])
        self.assertEqual(shown["jobs"][1]["after"], ["q1"])
        self.assertIn("q2 land --branch proof/x: waiting", self.mfg("queue", "show").stdout)
        self.assertEqual(self.mfg("queue", "cancel", "q2").returncode, 0)
        self.assertEqual(self.mfg("queue", "cancel", "q2").returncode, 1)

    def test_queue_add_external_audit(self):
        folder = self.root / "wt"
        (folder / "tools").mkdir(parents=True)
        (folder / "tools" / "mfg.py").write_text("")
        (folder / "vault/AnalysisBase/Lp").mkdir(parents=True)
        for name, author in (("N1", "claude"), ("N2", "codex"), ("Own", "antigravity")):
            (folder / f"vault/AnalysisBase/Lp/{name}.md").write_text(
                f'---\ntype: "theorem"\nauthored_by: ["{author}"]\n---\n\n## Statement\n\nX.\n')
        subprocess.run(["git", "init", "-q", "-b", "proof/x"], cwd=folder, check=True)
        result = self.mfg("queue", "add", "external-audit", "N1", "vault/AnalysisBase/Lp/N2.md",
                          "--system", "antigravity", "--folder", str(folder))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Queued q1: external-audit N1 N2, by antigravity, on proof/x", result.stdout)
        self.assertIn("audit-next antigravity", result.stdout)
        self.assertEqual(self.job("q1")["args"]["branch"], "proof/x")
        result = self.mfg("queue", "add", "land", "--branch", "proof/x", "--after", "q1")
        self.assertEqual(result.returncode, 0, result.stderr)
        shown = self.mfg("queue", "show").stdout
        self.assertIn("waiting for antigravity: 0 of 2 notes recorded", shown)
        self.assertIn("q2 land --branch proof/x: waiting", shown)
        for args in (["N1"], ["Own", "--system", "antigravity"], ["Missing", "--system", "antigravity"],
                     ["N1", "--system", "nobody"], ["--system", "antigravity"]):
            result = self.mfg("queue", "add", "external-audit", *args, "--folder", str(folder))
            self.assertNotEqual(result.returncode, 0, args)
        self.assertNotEqual(self.mfg("queue", "add", "land", "T", "--system", "antigravity").returncode, 0)
        self.assertEqual(self.mfg("queue", "cancel", "q1").returncode, 0)
        self.assertEqual(len(workqueue.read_state(self.qdir)["jobs"]), 2)

    def test_queue_add_refuses_malformed_jobs(self):
        for args in (["land"], ["land", "T", "--branch", "b"], ["codex-audit"],
                     ["delegate", "A", "B"], ["land", "T", "--effort", "low"],
                     ["codex-audit", "N", "--effort", "bad value"],
                     ["refresh-branch", "no-such-branch-anywhere"],
                     ["land", "T", "--after", "q7"]):
            result = self.mfg("queue", "add", *args)
            self.assertNotEqual(result.returncode, 0, args)
        self.assertEqual(workqueue.read_state(self.qdir)["jobs"], [])


def git(folder, *args):
    return subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True, check=True).stdout


NOTE = """---
title: N
---

Body {body}.

<!-- generated:start -->
## Formal status

{status}
<!-- generated:end -->
"""


class RefreshBranchTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name) / "repo"
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "config", "user.email", "test@example.com")
        git(self.repo, "config", "user.name", "Test")
        self.write({"reviews/N.json": json.dumps([{"system": "a"}]),
                    "docs/ledger.csv": "id,status\nN,old\n",
                    "docs/SPEC_CHANGES.md": "# Changes\n\n## One\n",
                    "vault/N.md": NOTE.format(body="one", status="old"),
                    "lean/A.lean": "theorem a : True := trivial\n"})
        self.commit("base")
        git(self.repo, "branch", "proof/x")
        self.tree = Path(self.tmp.name) / "tree"
        git(self.repo, "worktree", "add", "-q", str(self.tree), "proof/x")
        self.said = []

    def write(self, files, where=None):
        for path, text in files.items():
            target = (where or self.repo) / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)

    def commit(self, message, where=None):
        git(where or self.repo, "add", "-A")
        git(where or self.repo, "commit", "-q", "-m", message)

    def refresh(self):
        return workqueue.refresh_branch(self.tree, "proof/x", say=self.said.append)

    def test_a_delegated_clone_fetches_main_from_its_origin_first(self):
        clone = Path(self.tmp.name) / "clone"
        git(self.tmp.name, "clone", "-q", str(self.repo), str(clone))
        git(clone, "config", "user.email", "test@example.com")
        git(clone, "config", "user.name", "Test")
        git(clone, "switch", "-q", "-c", "work/T")
        self.write({"lean/C.lean": "theorem c : True := trivial\n"}, clone)
        self.commit("clone work", clone)
        self.write({"lean/Landed.lean": "theorem l : True := trivial\n"})
        self.commit("landed on main after the clone was made")
        self.assertEqual(workqueue.refresh_branch(clone, "work/T", say=self.said.append), 0, self.said)
        self.assertTrue((clone / "lean/Landed.lean").exists(), self.said)
        self.assertTrue((clone / "lean/C.lean").exists())

    def test_record_only_conflicts_are_resolved(self):
        self.write({"reviews/N.json": json.dumps([{"system": "a"}, {"system": "main"}]),
                    "docs/ledger.csv": "id,status\nN,main\n",
                    "docs/SPEC_CHANGES.md": "# Changes\n\n## One\n\n## From main\n",
                    "vault/N.md": NOTE.format(body="one", status="main's")})
        self.commit("main moves")
        self.write({"reviews/N.json": json.dumps([{"system": "a"}, {"system": "branch"}]),
                    "docs/ledger.csv": "id,status\nN,branch\n",
                    "docs/SPEC_CHANGES.md": "# Changes\n\n## One\n\n## From the branch\n",
                    "vault/N.md": NOTE.format(body="two", status="branch's"),
                    "lean/B.lean": "theorem b : True := trivial\n"}, self.tree)
        self.commit("branch work", self.tree)
        self.assertEqual(self.refresh(), 0, self.said)
        self.assertEqual(json.loads((self.tree / "reviews/N.json").read_text())[-1], {"system": "main"})
        self.assertIn("1 entries only the branch had were dropped", "\n".join(self.said))
        self.assertEqual((self.tree / "docs/ledger.csv").read_text(), "id,status\nN,main\n")
        spec = (self.tree / "docs/SPEC_CHANGES.md").read_text()
        self.assertIn("## From main", spec)
        self.assertIn("## From the branch", spec)
        self.assertNotIn("<<<<", spec)
        note = (self.tree / "vault/N.md").read_text()
        self.assertIn("Body two.", note)
        self.assertIn("main's", note)
        self.assertNotIn("branch's", note)
        parents = git(self.tree, "log", "-1", "--format=%P").split()
        self.assertEqual(len(parents), 2)
        self.assertIn("Record-only conflicts resolved", git(self.tree, "log", "-1", "--format=%B"))
        self.assertEqual(git(self.tree, "status", "--porcelain"), "")

    def test_any_other_conflict_stops_and_leaves_the_branch(self):
        self.write({"lean/A.lean": "theorem a : 1 = 1 := rfl\n",
                    "docs/ledger.csv": "id,status\nN,main\n"})
        self.commit("main moves")
        self.write({"lean/A.lean": "theorem a : 2 = 2 := rfl\n",
                    "docs/ledger.csv": "id,status\nN,branch\n"}, self.tree)
        self.commit("branch work", self.tree)
        before = git(self.tree, "rev-parse", "HEAD")
        self.assertEqual(self.refresh(), 1)
        self.assertIn("lean/A.lean: not a record", "\n".join(self.said))
        self.assertEqual(git(self.tree, "rev-parse", "HEAD"), before)
        self.assertEqual(git(self.tree, "status", "--porcelain"), "")

    def test_a_note_whose_text_both_sides_changed_stops(self):
        self.write({"vault/N.md": NOTE.format(body="main", status="x")})
        self.commit("main moves")
        self.write({"vault/N.md": NOTE.format(body="branch", status="y")}, self.tree)
        self.commit("branch work", self.tree)
        self.assertEqual(self.refresh(), 1)
        self.assertIn("both sides changed the note's text", "\n".join(self.said))

    def test_a_proof_record_takes_mains_and_a_written_proof_stops(self):
        page = '---\nnote: "N"\nlean_digest: "{0}"\n---\n\n<!-- generated:start -->\n{0}\n' \
               '<!-- generated:end -->\n{1}'
        record, written = "vault/_proofs/A/L/N.proof.md", "vault/_proofs/A/L/W.proof.md"
        self.write({record: page.format("base", ""), written: page.format("base", "\n## Proof\n")})
        self.commit("pages")
        git(self.tree, "merge", "-q", "main")
        self.write({record: page.format("main", ""), written: page.format("main", "\n## Proof\n")})
        self.commit("main moves")
        self.write({record: page.format("branch", "")}, self.tree)
        self.commit("branch work", self.tree)
        self.assertEqual(self.refresh(), 0, self.said)
        self.assertEqual((self.tree / record).read_text(), page.format("main", ""))
        self.assertIn("main's proof record", "\n".join(self.said))
        self.write({written: page.format("main2", "\n## Proof\n\nMain.\n")})
        self.commit("main writes")
        self.write({written: page.format("branch2", "\n## Proof\n\nBranch.\n")}, self.tree)
        self.commit("branch writes", self.tree)
        self.assertEqual(self.refresh(), 1)
        self.assertIn(f"{written}: both sides changed the note's text", "\n".join(self.said))

    def test_a_proof_record_deleted_on_one_side_takes_mains_side(self):
        page = '---\nnote: "{0}"\n---\n\n<!-- generated:start -->\n{1}\n<!-- generated:end -->\n'
        gone, kept = "vault/_proofs/A/L/Gone.proof.md", "vault/_proofs/A/L/Kept.proof.md"
        self.write({gone: page.format("Gone", "base"), kept: page.format("Kept", "base")})
        self.commit("pages")
        git(self.tree, "merge", "-q", "main")
        (self.repo / gone).unlink()
        self.write({kept: page.format("Kept", "main")})
        self.commit("main deletes one record and rewrites another")
        self.write({gone: page.format("Gone", "branch")}, self.tree)
        (self.tree / kept).unlink()
        self.commit("the branch does the opposite", self.tree)
        self.assertEqual(self.refresh(), 0, self.said)
        self.assertFalse((self.tree / gone).exists())
        self.assertEqual((self.tree / kept).read_text(), page.format("Kept", "main"))
        self.assertIn("main deleted this proof record", "\n".join(self.said))
        self.assertEqual(git(self.tree, "status", "--porcelain"), "")

    def test_a_clean_merge_and_the_refusals(self):
        self.write({"lean/C.lean": "-- main\n"})
        self.commit("main moves")
        self.assertEqual(self.refresh(), 0)
        self.assertTrue((self.tree / "lean/C.lean").exists())
        self.write({"lean/A.lean": "-- dirty\n"}, self.tree)
        self.assertEqual(self.refresh(), 2)
        self.assertIn("uncommitted changes", self.said[-1])
        self.assertEqual(workqueue.refresh_branch(self.repo, "proof/x", say=self.said.append), 2)
        self.assertEqual(workqueue.refresh_branch(self.repo, "main", say=self.said.append), 2)

    def test_the_queue_runs_it_in_the_worktree(self):
        self.write({"docs/ledger.csv": "id,status\nN,main\n"})
        self.commit("main moves")
        self.write({"docs/ledger.csv": "id,status\nN,branch\n"}, self.tree)
        self.commit("branch work", self.tree)
        qdir = Path(self.tmp.name) / "queue"
        job = workqueue.add("refresh-branch", {"branch": "proof/x"}, self.tree, qdir=qdir)
        fakes = Fakes(Path(self.tmp.name))
        scheduler = workqueue.Scheduler(fakes.machine(), qdir, say=lambda _: None)
        deadline = time.monotonic() + 20
        while workqueue.find(workqueue.read_state(qdir), job["id"])["state"] == "running" \
                or workqueue.find(workqueue.read_state(qdir), job["id"])["state"] == "waiting":
            self.assertLess(time.monotonic(), deadline)
            scheduler.step()
            time.sleep(0.05)
        record = workqueue.find(workqueue.read_state(qdir), job["id"])
        self.assertEqual(record["state"], "done", Path(record["history"][-1]["log"]).read_text())
        self.assertEqual((self.tree / "docs/ledger.csv").read_text(), "id,status\nN,main\n")


if __name__ == "__main__":
    unittest.main()
