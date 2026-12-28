"""Queue priorities and the release's scope, the audits a merge may invalidate, and the list of
what needs a person. Nothing is compiled, and the queue is always a temporary one."""
import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import mfg  # noqa: E402
import workqueue  # noqa: E402


def git(folder, *args):
    return subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True,
                          check=True).stdout.strip()


class Case(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        self.qdir = self.base / "queue"
        self.root = self.base / "root"
        (self.root / "tools").mkdir(parents=True)
        (self.root / "tools" / "mfg.py").write_text("", encoding="utf-8")
        patch = mock.patch.dict(os.environ, {workqueue.DIR_VARIABLE: str(self.qdir),
                                             mfg.buildlock.PATH_VARIABLE: str(self.base / "build.lock")})
        patch.start()
        self.addCleanup(patch.stop)

    def add(self, kind, args, **options):
        return workqueue.add(kind, args, self.root, **options)["id"]

    def edit(self, job_id, **fields):
        with workqueue.locked() as data:
            workqueue.find(data, job_id).update(fields)

    def note(self, part, chapter, name):
        path = self.root / "vault" / part / chapter / f"{name}.md"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("x", encoding="utf-8")


class PriorityTests(Case):
    def test_jobs_are_looked_at_by_priority_and_then_in_order(self):
        a = self.add("delegate", {"task": "A"})
        b = self.add("delegate", {"task": "B"}, priority=50)
        c = self.add("delegate", {"task": "C"})
        d = self.add("delegate", {"task": "D"}, priority=50)
        jobs = workqueue.read_state()["jobs"]
        self.assertEqual([j["id"] for j in workqueue.in_order(jobs)], [b, d, a, c])
        self.assertEqual([j["id"] for j in workqueue.summary()["jobs"]], [b, d, a, c])

    def test_a_job_from_before_priorities_counts_as_ordinary(self):
        a = self.add("delegate", {"task": "A"})
        with workqueue.locked() as data:
            del workqueue.find(data, a)["priority"]
        b = self.add("delegate", {"task": "B"}, priority=10)
        self.assertEqual([j["id"] for j in workqueue.in_order(workqueue.read_state()["jobs"])], [b, a])

    def test_a_waiting_jobs_place_can_be_changed_and_a_finished_ones_cannot(self):
        a = self.add("delegate", {"task": "A"})
        self.assertIn("priority 20 (it had 100)", workqueue.prioritize(a, 20))
        self.assertIn("priority 20", "\n".join(workqueue.show_lines(workqueue.summary())))
        self.edit(a, state="done", finished=workqueue.now())
        with self.assertRaises(ValueError):
            workqueue.prioritize(a, 5)
        with self.assertRaises(ValueError):
            workqueue.prioritize("q99", 5)

    def test_the_scheduler_starts_the_lower_number_first(self):
        fake = self.base / "fake.py"
        fake.write_text("import sys, time\nopen(%r, 'a').write(sys.argv[2] + '\\n')\ntime.sleep(0.4)\n"
                        % str(self.base / "calls"), encoding="utf-8")
        machine = workqueue.Machine(
            mfg_argv=lambda folder: [sys.executable, str(fake)], dispatches=lambda: [],
            is_alive=lambda pid: False, budget_refusal=lambda: "", slot_holder=lambda: None,
            landing=lambda folder: None, codex_processes=lambda own: [], is_codex=lambda pid: False)
        scheduler = workqueue.Scheduler(machine, self.qdir, say=lambda text: None)
        self.add("delegate", {"task": "ordinary"})
        self.add("delegate", {"task": "first"}, priority=50)
        for _ in range(200):  # Both commit on main, so they run one after the other.
            scheduler.step()
            if all(j["state"] == "done" for j in workqueue.read_state()["jobs"]):
                break
            __import__("time").sleep(0.05)
        for child in scheduler.children:
            child.wait(timeout=10)
        self.assertEqual((self.base / "calls").read_text().split(), ["first", "ordinary"])


class ScopeTests(Case):
    def setUp(self):
        super().setUp()
        (self.root / "docs" / "release").mkdir(parents=True)
        (self.root / "docs" / "release" / "scope.toml").write_text(
            '[v0_1]\nAnalysisBase = ["Lp"]\nPapers = ["GomesUcer2026"]\n', encoding="utf-8")
        self.note("AnalysisBase", "Lp", "In-Scope")
        self.note("NumericsBase", "FiniteElements", "Mesh-Thing")
        self.note("Papers", "GomesUcer2026", "GU-Thing")

    def test_the_scope_is_read_from_the_file_and_a_missing_file_is_no_scope(self):
        self.assertEqual(mfg.release_scope(self.root), {("AnalysisBase", "Lp"), ("Papers", "GomesUcer2026")})
        self.assertEqual(mfg.release_scope(self.base), set())

    def test_a_note_is_in_scope_by_where_its_file_is(self):
        self.assertTrue(mfg.in_release_scope(self.root, self.root, "In-Scope"))
        self.assertTrue(mfg.in_release_scope(self.root, self.root, "GU-Thing"))
        self.assertFalse(mfg.in_release_scope(self.root, self.root, "Mesh-Thing"))
        self.assertFalse(mfg.in_release_scope(self.root, self.root, "No-Such-Note"))

    def test_an_audit_with_a_note_of_the_scope_goes_first_unless_told_otherwise(self):
        def priority(kind, notes, asked=None):
            return mfg.queue_priority(self.root, kind, {"notes": notes}, self.root, asked)
        self.assertEqual(priority("codex-audit", ["Mesh-Thing", "In-Scope"]), workqueue.SCOPE_PRIORITY)
        self.assertEqual(priority("codex-audit", ["Mesh-Thing"]), workqueue.PRIORITY)
        self.assertEqual(priority("codex-audit", ["In-Scope"], asked=200), 200)
        self.assertEqual(mfg.queue_priority(self.root, "land", {"branches": ["b"]}, self.root, None),
                         workqueue.PRIORITY)

    def test_the_real_scope_file_names_existing_chapters_and_papers(self):
        # The scope grew from the 15 chapters and papers of 29 November 2026 to 22 on
        # 9 December. A paper the owner has added whose package hasn't landed yet has no folder
        # on main: name it here, and take it out once it lands.
        pending_landing = {("Papers", "AshrafyanGomes2026")}
        real = mfg.release_scope(TOOLS.parent)
        self.assertGreaterEqual(len(real), 15)
        self.assertIn(("PDEBase", "HamiltonJacobi"), real)
        for part, chapter in real - pending_landing:
            self.assertTrue((TOOLS.parent / "vault" / part / chapter).is_dir(), (part, chapter))

    def test_scope_first_reorders_the_waiting_audits_and_leaves_a_hand_set_one(self):
        outside = self.add("codex-audit", {"notes": ["Mesh-Thing"]})
        inside = self.add("codex-audit", {"notes": ["In-Scope"]})
        by_hand = self.add("codex-audit", {"notes": ["GU-Thing"]}, priority=7)
        running = self.add("codex-audit", {"notes": ["In-Scope", "GU-Thing"]})
        self.edit(running, state="running")
        with mock.patch("builtins.print"):
            self.assertEqual(mfg.queue_scope_first(self.root), 0)
        found = {j["id"]: j["priority"] for j in workqueue.read_state()["jobs"]}
        self.assertEqual(found, {outside: 100, inside: 50, by_hand: 7, running: 100})


class AttentionTests(Case):
    def setUp(self):
        super().setUp()
        self.work = self.base / "work"
        self.free = 100.0
        for name, fake in (("work_root", lambda: self.work), ("free_disk_gb", lambda *a: self.free),
                           ("open_worktrees", lambda root: []), ("main_checkout", lambda root: root)):
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)
        patch = mock.patch.object(workqueue, "scheduler_holder", lambda *a: {"pid": 1})
        patch.start()
        self.addCleanup(patch.stop)

    def fail(self, job_id, hours=1.0, said="Refused: it doesn't merge cleanly with main"):
        log = self.base / f"{job_id}.log"
        log.write_text(f"$ command\n{said}\n  total  3.0 s\n", encoding="utf-8")
        when = (datetime.now(timezone.utc) - timedelta(hours=hours)).isoformat(timespec="seconds")
        self.edit(job_id, state="failed", finished=when, reason="land exited with 1",
                  history=[{"step": "land", "exit": 1, "log": str(log)}])

    def test_nothing_to_say_when_all_is_well(self):
        self.add("land", {"branches": ["a"]})
        self.assertEqual(mfg.attention(self.root), [])

    def test_a_failed_job_is_listed_with_its_reason_and_what_waits_behind_it(self):
        audit = self.add("codex-audit", {"notes": ["N"]})
        land = self.add("land", {"branches": ["a"]}, after=[audit])
        self.fail(audit, said="N: refused: reviews/N.comparison.md doesn't meet the audit form")
        lines = mfg.attention(self.root)
        self.assertEqual(len(lines), 1)
        self.assertIn(f"{audit} codex-audit N failed 1 hours ago, and {land} waits behind it", lines[0])
        self.assertIn("doesn't meet the audit form", lines[0])
        self.assertIn(f"queue retry {audit}", lines[0])

    def test_a_failure_is_listed_once_by_its_latest_and_not_once_queued_again(self):
        first = self.add("land", {"branches": ["a"]})
        self.fail(first, hours=5)
        second = self.add("land", {"branches": ["a"]})
        self.fail(second, hours=1)
        lines = mfg.attention(self.root)
        self.assertEqual(len(lines), 1)
        self.assertTrue(lines[0].startswith(second))
        self.add("land", {"branches": ["a"]})  # Queued again: nothing left to do about the failures.
        self.assertEqual(mfg.attention(self.root), [])

    def test_an_audit_of_several_notes_is_replaced_only_when_all_are_queued_again(self):
        job = self.add("codex-audit", {"notes": ["N1", "N2"]})
        self.fail(job)
        self.add("codex-audit", {"notes": ["N1"]})
        self.assertEqual(len(mfg.attention(self.root)), 1)
        self.add("codex-audit", {"notes": ["N2", "N3"]})
        self.assertEqual(mfg.attention(self.root), [])

    def test_an_old_failure_is_dropped(self):
        job = self.add("land", {"branches": ["a"]})
        self.fail(job, hours=mfg.ATTENTION_FAILED_HOURS + 1)
        self.assertEqual(mfg.attention(self.root), [])

    def test_a_job_waiting_on_a_cancelled_one_is_listed(self):
        first = self.add("codex-audit", {"notes": ["N"]})
        second = self.add("land", {"branches": ["a"]}, after=[first])
        self.edit(first, state="cancelled")
        self.assertIn(f"{second} land --branch a waits for {first}, which was cancelled",
                      mfg.attention(self.root)[0])

    def test_a_quarantined_cache_and_low_disk_come_first(self):
        job = self.add("land", {"branches": ["a"]})
        self.fail(job)
        (self.work / "replay-cache").mkdir(parents=True)
        (self.work / "replay-cache" / "QUARANTINE").write_text("a receipt is wrong", encoding="utf-8")
        self.free = 9.0
        lines = mfg.attention(self.root)
        self.assertIn("QUARANTINED", lines[0])
        self.assertIn("9 GB of disk is free", lines[1])
        self.assertTrue(lines[2].startswith(job))

    def test_an_audit_left_waiting_for_a_person_driven_system_is_listed_after_half_a_day(self):
        job = self.add("external-audit", {"notes": ["N"], "system": "antigravity", "branch": "b"})
        self.assertEqual(mfg.attention(self.root), [])
        old = (datetime.now(timezone.utc) - timedelta(hours=20)).isoformat(timespec="seconds")
        self.edit(job, created=old)
        line = mfg.attention(self.root)[0]
        self.assertIn(f"{job} has waited 20 hours for antigravity to audit N", line)
        self.assertIn("audit-next antigravity", line)

    def test_waiting_jobs_with_no_scheduler_and_too_many_worktrees_are_listed(self):
        self.add("land", {"branches": ["a"]})
        with mock.patch.object(workqueue, "scheduler_holder", lambda *a: None), \
                mock.patch.object(mfg, "open_worktrees", lambda root: ["b"] * (mfg.WORKTREE_CAP + 1)):
            lines = mfg.attention(self.root)
        self.assertIn("no scheduler runs", lines[0])
        self.assertIn("worktrees hold work that isn't on main", lines[1])

    def test_it_changes_nothing(self):
        job = self.add("land", {"branches": ["a"]})
        self.fail(job)
        before = (self.qdir / "state.json").read_text()
        mfg.attention(self.root)
        self.assertEqual((self.qdir / "state.json").read_text(), before)


class LastLineTests(Case):
    def last(self, text):
        log = self.base / "x.log"
        log.write_text(text, encoding="utf-8")
        return workqueue.last_line(log)

    def test_a_refusal_is_the_reason_whatever_follows_it(self):
        self.assertEqual(self.last("building\nRefused: main is busy\n  total   3.0 s\n"),
                         "Refused: main is busy")
        self.assertEqual(self.last("FAIL: N: its statement has no note\nPhase times for x\n  total 2 s\n"),
                         "FAIL: N: its statement has no note")

    def test_a_refusal_that_ends_in_a_colon_takes_its_first_item(self):
        self.assertEqual(self.last("Refused, since section 7 isn't met:\n- N still needs: agent\n- more\n"),
                         "Refused, since section 7 isn't met: N still needs: agent")

    def test_without_a_refusal_it_is_the_last_line_that_says_something(self):
        self.assertEqual(self.last("one\ntwo\n  total 3 s\n\n"), "two")
        self.assertEqual(workqueue.last_line(self.base / "missing.log"), "")


class AuditsAtRiskTests(Case):
    """A branch's audits may be invalidated by merging main only where main changed a file that
    the note's declarations, or their closure, are in."""

    def setUp(self):
        super().setUp()
        self.repo = self.base / "repo"
        (self.repo / "lean").mkdir(parents=True)
        (self.repo / "reviews").mkdir()
        for name in ("A", "B", "Dep"):
            (self.repo / "lean" / f"{name}.lean").write_text(f"-- {name}\n", encoding="utf-8")
        (self.repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "config", "user.name", "tester")
        git(self.repo, "config", "user.email", "t@example.com")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "first")
        git(self.repo, "switch", "-q", "-c", "proof/x")
        self.reviews = {"NoteA": [{"kind": "agent", "system": "codex", "fingerprint": "f", "date": "d"}],
                        "NoteB": [{"kind": "agent", "system": "codex", "fingerprint": "g", "date": "d"}],
                        "Unaudited": []}
        for name, rows in self.reviews.items():
            (self.repo / "reviews" / f"{name}.json").write_text(json.dumps(rows), encoding="utf-8")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "audits")
        notes = {"NoteA": SimpleNamespace(id="NoteA", lean=["declA"]),
                 "NoteB": SimpleNamespace(id="NoteB", lean=["declB"]),
                 "Unaudited": SimpleNamespace(id="Unaudited", lean=["declA"])}
        production = {"requested": {"declA": {"module": "A", "local_closure": [{"name": "dep"}]},
                                    "declB": {"module": "B", "local_closure": []}},
                      "project": [{"name": "dep", "module": "Dep"}]}
        self.current = True
        for target, name, fake in (
                (mfg.project, "input_hash", lambda root: "h" if self.current else "other"),
                (mfg, "empty_exports", lambda root: False),
                (mfg, "read_exports", lambda directory: (production, {}, {})),
                (mfg.project, "load_notes", lambda root: notes),
                (mfg.project, "module_path", lambda root, module: root / "lean" / f"{module}.lean")):
            patch = mock.patch.object(target, name, fake)
            patch.start()
            self.addCleanup(patch.stop)
        marker = self.repo / ".lake" / "build" / "lean4mfg" / "inputs.sha"
        marker.parent.mkdir(parents=True)
        marker.write_text("h", encoding="utf-8")

    def main_changes(self, *names):
        git(self.repo, "switch", "-q", "main")
        for name in names:
            (self.repo / "lean" / f"{name}.lean").write_text("-- changed on main\n", encoding="utf-8")
        git(self.repo, "commit", "-q", "-am", "main moves")
        git(self.repo, "switch", "-q", "proof/x")

    def test_nothing_is_at_risk_when_main_changed_nothing_the_notes_use(self):
        found, why = mfg.audits_at_risk(self.repo)
        self.assertEqual((found, why), ([], ""))
        self.assertIn("leaves the audits as they are", mfg.audits_at_risk_lines(self.repo)[0])

    def test_a_note_is_named_when_main_changed_its_module_or_one_in_its_closure(self):
        self.main_changes("Dep")
        self.assertEqual(mfg.audits_at_risk(self.repo)[0], [("NoteA", ["lean/Dep.lean"])])
        self.main_changes("B")
        self.assertEqual([note for note, _ in mfg.audits_at_risk(self.repo)[0]], ["NoteA", "NoteB"])
        lines = mfg.audits_at_risk_lines(self.repo)
        self.assertIn("may invalidate the audits of 2 notes", lines[0])
        self.assertIn("- NoteA: lean/Dep.lean", lines[1])

    def test_a_note_whose_audits_main_already_has_is_not_named(self):
        git(self.repo, "switch", "-q", "main")
        (self.repo / "reviews").mkdir(exist_ok=True)
        (self.repo / "reviews" / "NoteA.json").write_text(json.dumps(self.reviews["NoteA"]), encoding="utf-8")
        (self.repo / "lean" / "Dep.lean").write_text("-- changed on main\n", encoding="utf-8")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "main has the audit, and moves")
        git(self.repo, "switch", "-q", "proof/x")
        self.assertEqual(mfg.audits_at_risk(self.repo)[0], [])

    def test_with_a_stale_export_it_says_it_cannot_tell(self):
        self.current = False
        found, why = mfg.audits_at_risk(self.repo)
        self.assertIsNone(found)
        self.assertIn("out of date", why)
        self.assertEqual(mfg.audits_at_risk_lines(self.repo), [why])


class DependencyTests(Case):
    def test_a_waiting_jobs_dependencies_can_be_changed(self):
        a = self.add("codex-audit", {"notes": ["A"]})
        b = self.add("refresh-branch", {"branch": "x"})
        c = self.add("land", {"branches": ["x"]}, after=[a])
        self.assertIn(f"{c} now waits for {b} (it waited for {a})", workqueue.set_after(c, [b]))
        self.assertEqual(workqueue.find(workqueue.read_state(), c)["after"], [b])
        self.assertIn("now waits for nothing", workqueue.set_after(c, []))

    def test_what_makes_no_sense_is_refused(self):
        a = self.add("codex-audit", {"notes": ["A"]})
        b = self.add("land", {"branches": ["x"]}, after=[a])
        for job, after in ((b, ["q99"]), ("q99", [a]), (b, [b]), (a, [b])):
            with self.assertRaises(ValueError, msg=(job, after)):
                workqueue.set_after(job, after)
        self.edit(b, state="running")
        with self.assertRaises(ValueError):
            workqueue.set_after(b, [])


class ExternalAuditTests(Case):
    """An external-audit job is done when its system has audited the version it is for."""

    def setUp(self):
        super().setUp()
        (self.root / "reviews").mkdir()

    def record(self, note, **entry):
        path = self.root / "reviews" / f"{note}.json"
        rows = json.loads(path.read_text()) if path.exists() else []
        path.write_text(json.dumps(rows + [entry]), encoding="utf-8")

    def test_an_audit_made_just_before_the_job_counts_when_the_job_knows_the_version(self):
        before = (datetime.now(timezone.utc) - timedelta(minutes=1)).isoformat(timespec="seconds")
        self.record("N", kind="agent", system="antigravity", fingerprint="current", date=before)
        job = self.add("external-audit", {"notes": ["N"], "system": "antigravity", "branch": "b"})
        self.assertEqual(workqueue.external_recorded(workqueue.find(workqueue.read_state(), job)), [])
        said = workqueue.set_fingerprints(job, {"N": "current"})
        self.assertIn("1 of 1 notes recorded", said)
        self.assertEqual(workqueue.external_recorded(workqueue.find(workqueue.read_state(), job)), ["N"])

    def test_an_old_audit_of_another_version_does_not_count(self):
        before = (datetime.now(timezone.utc) - timedelta(days=2)).isoformat(timespec="seconds")
        self.record("N", kind="agent", system="antigravity", fingerprint="old", date=before)
        self.record("N", kind="agent", system="codex", fingerprint="current", date=before)
        job = self.add("external-audit", {"notes": ["N"], "system": "antigravity", "branch": "b",
                                          "fingerprints": {"N": "current"}})
        self.assertEqual(workqueue.external_recorded(workqueue.find(workqueue.read_state(), job)), [])

    def test_an_audit_made_since_the_job_counts_as_before(self):
        job = self.add("external-audit", {"notes": ["N"], "system": "antigravity", "branch": "b"})
        after = (datetime.now(timezone.utc) + timedelta(minutes=1)).isoformat(timespec="seconds")
        self.record("N", kind="objection", system="antigravity", fingerprint="whatever", date=after)
        self.assertEqual(workqueue.external_recorded(workqueue.find(workqueue.read_state(), job)), ["N"])

    def test_the_versions_come_from_a_current_export_or_not_at_all(self):
        records = {"N": {"fingerprint": "f1"}, "M": {"fingerprint": ""}}
        with mock.patch.object(mfg, "read_state", lambda folder: (records, {})):
            self.assertEqual(mfg.note_fingerprints(self.root, ["N"]), {"N": "f1"})
            self.assertEqual(mfg.note_fingerprints(self.root, ["N", "M"]), {})  # One has none.
        with mock.patch.object(mfg, "read_state", lambda folder: None):
            self.assertEqual(mfg.note_fingerprints(self.root, ["N"]), {})

    def test_the_command_fills_in_a_waiting_job_and_says_when_it_cannot(self):
        job = self.add("external-audit", {"notes": ["N"], "system": "antigravity", "branch": "b"})
        with mock.patch("builtins.print"), mock.patch.object(mfg, "read_state", lambda folder: None):
            self.assertEqual(mfg.queue_fingerprints(job), 1)
        with mock.patch("builtins.print"), \
                mock.patch.object(mfg, "read_state", lambda folder: ({"N": {"fingerprint": "f"}}, {})):
            self.assertEqual(mfg.queue_fingerprints(job), 0)
            self.assertEqual(mfg.queue_fingerprints("q99"), 1)
        self.assertEqual(workqueue.find(workqueue.read_state(), job)["args"]["fingerprints"], {"N": "f"})


class WorktreeLimitTests(Case):
    def refusal(self, count, root=None, **env):
        main = self.base / "main"
        with mock.patch.object(mfg, "main_checkout", lambda r: main), \
                mock.patch.object(mfg, "open_worktrees", lambda r: ["b"] * count), \
                mock.patch.dict(os.environ, env):
            os.environ.pop(mfg.buildlock.PATH_VARIABLE, None)  # As outside a test.
            return mfg.over_the_worktree_limit(root or self.base / "new")

    def test_under_the_limit_a_new_worktree_is_compiled(self):
        self.assertEqual(self.refusal(mfg.WORKTREE_LIMIT), "")

    def test_over_the_limit_it_is_refused_with_what_to_do(self):
        said = self.refusal(mfg.WORKTREE_LIMIT + 1)
        self.assertIn("over the limit", said)
        self.assertIn("MFG_OVER_LIMIT=1", said)

    def test_a_person_can_go_over_and_the_main_checkout_is_never_refused(self):
        self.assertEqual(self.refusal(mfg.WORKTREE_LIMIT + 1, MFG_OVER_LIMIT="1"), "")
        self.assertEqual(self.refusal(mfg.WORKTREE_LIMIT + 1, root=self.base / "main"), "")

    def test_the_limit_is_above_the_number_that_only_warns(self):
        self.assertGreater(mfg.WORKTREE_LIMIT, mfg.WORKTREE_CAP)


class RecordingTests(Case):
    def test_the_export_is_brought_up_to_date_before_the_records_lock_is_taken(self):
        seen = []

        def prepare(root):
            seen.append(mfg.buildlock.holder(kind="records") is not None)
        with mock.patch.object(mfg, "prepare_export", prepare):
            with mfg.recording(self.root, "an audit"):
                seen.append(mfg.buildlock.mine(mfg.buildlock.holder(kind="records"), "records"))
        self.assertEqual(seen, [False, True])  # Prepared with no lock held, then the lock.
        self.assertIsNone(mfg.buildlock.holder(kind="records"))

    def test_the_lock_is_given_back_while_a_stale_export_is_rebuilt(self):
        seen, current = [], iter([False, True])

        def prepare(root):
            seen.append(("prepare", mfg.buildlock.holder(kind="records") is not None))

        def is_current(root):
            seen.append(("look", mfg.buildlock.mine(mfg.buildlock.holder(kind="records"), "records")))
            return next(current)
        with mock.patch.object(mfg, "prepare_export", prepare), \
                mock.patch.object(mfg, "export_is_current", is_current), \
                contextlib.redirect_stdout(io.StringIO()) as said:
            with mfg.recording(self.root, "an audit"):
                self.assertTrue(mfg.buildlock.mine(mfg.buildlock.holder(kind="records"), "records"))
        # Looked at under the lock, found stale, prepared again with no lock held, and then kept.
        self.assertEqual(seen, [("prepare", False), ("look", True), ("prepare", False), ("look", True)])
        self.assertIn("given back", said.getvalue())
        self.assertIsNone(mfg.buildlock.holder(kind="records"))

    def test_after_its_rounds_the_lock_is_kept_whatever_the_export(self):
        prepared = []
        with mock.patch.object(mfg, "prepare_export", lambda root: prepared.append(1)), \
                mock.patch.object(mfg, "export_is_current", lambda root: False), \
                contextlib.redirect_stdout(io.StringIO()):
            with mfg.recording(self.root, "an audit"):
                self.assertTrue(mfg.buildlock.mine(mfg.buildlock.holder(kind="records"), "records"))
        self.assertEqual(len(prepared), mfg.RECORDING_ROUNDS)

    def test_the_lock_is_released_when_the_body_fails(self):
        with self.assertRaises(ValueError):
            with mfg.recording(self.root, "an audit"):
                raise ValueError
        self.assertIsNone(mfg.buildlock.holder(kind="records"))

    def test_preparing_computes_and_leaves_a_failure_for_the_command_to_report(self):
        with mock.patch.object(mfg, "compute", mock.Mock(side_effect=RuntimeError("no build"))) as compute:
            with mock.patch.dict(os.environ):
                os.environ.pop(mfg.buildlock.PATH_VARIABLE)
                mfg.prepare_export(self.root)  # It doesn't raise.
            compute.assert_called_once_with(self.root)

    def test_under_a_tests_lock_nothing_is_computed(self):
        with mock.patch.object(mfg, "compute") as compute:
            mfg.prepare_export(self.root)
        compute.assert_not_called()


class BringsAuditsTests(Case):
    def test_a_branch_that_changes_a_review_record_brings_audits(self):
        repo = self.base / "repo"
        (repo / "reviews").mkdir(parents=True)
        (repo / "a.txt").write_text("a\n", encoding="utf-8")
        git(repo, "init", "-q", "-b", "main")
        git(repo, "config", "user.name", "tester")
        git(repo, "config", "user.email", "t@example.com")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "first")
        for branch, path in (("plain", "b.txt"), ("audited", "reviews/N.json")):
            git(repo, "switch", "-q", "-c", branch, "main")
            (repo / path).write_text("x\n", encoding="utf-8")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", branch)
        git(repo, "switch", "-q", "main")
        self.assertFalse(workqueue.brings_audits(repo, "plain"))
        self.assertTrue(workqueue.brings_audits(repo, "audited"))
        self.assertTrue(workqueue.brings_audits(repo, "no-such-branch"))  # Unknown: alone.


if __name__ == "__main__":
    unittest.main()
