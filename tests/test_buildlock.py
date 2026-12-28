"""Tests of the machine-wide build slot. No Lean is compiled, and the lock file is always a
temporary one, never the real one."""
import contextlib
import io
import json
import os
import subprocess
import sys
import threading
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import buildlock  # noqa: E402
import mfg  # noqa: E402


def quiet(_text):
    pass


class SlotCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.lock = Path(self.tmp.name) / "work" / "build.lock"
        patch = mock.patch.dict(os.environ, {buildlock.PATH_VARIABLE: str(self.lock)})
        patch.start()
        self.addCleanup(patch.stop)
        for _, variable, _ in buildlock.KINDS.values():
            os.environ.pop(variable, None)

    def environment(self, inherit: bool) -> dict:
        """What a child sees: this test's lock file, and our tokens only if it is our child."""
        env = dict(os.environ)
        if not inherit:
            for _, variable, _ in buildlock.KINDS.values():
                env.pop(variable, None)
        return env

    def child(self, code: str, inherit: bool = False, cwd=None) -> subprocess.Popen:
        env = self.environment(inherit)
        return subprocess.Popen([sys.executable, "-c", "import sys; sys.path.insert(0, %r)\n%s"
                                 % (str(TOOLS), code)], env=env, stdout=subprocess.PIPE,
                                text=True, cwd=cwd)

    def holding_child(self, release: Path, kind: str = "build", cwd=None) -> subprocess.Popen:
        """A stranger holding one of the locks until the file `release` exists."""
        child = self.child(
            "import buildlock, pathlib, time\n"
            f"with buildlock.hold('a stranger', kind={kind!r}):\n"
            "    print('ready', flush=True)\n"
            f"    while not pathlib.Path({str(release)!r}).exists():\n"
            "        time.sleep(0.05)\n", cwd=cwd)
        self.assertEqual(child.stdout.readline().strip(), "ready")
        self.addCleanup(child.stdout.close)
        self.addCleanup(child.wait)
        self.addCleanup(release.write_text, "", "utf-8")  # Runs first, so the child always ends.
        return child

    def mfg(self, *args, cwd=None, inherit=False):
        return subprocess.run([sys.executable, str(TOOLS / "mfg.py"), *args], cwd=cwd,
                              capture_output=True, text=True, env=self.environment(inherit))


class AcquireTests(SlotCase):
    def test_acquire_records_the_holder_and_release_frees_it(self):
        self.assertIsNone(buildlock.holder())
        with buildlock.hold("testing", command="a command") as slot:
            record = buildlock.holder()
            self.assertEqual(record["pid"], os.getpid())
            self.assertEqual(record["command"], "a command")
            self.assertEqual(record["purpose"], "testing")
            self.assertEqual(record["cwd"], os.getcwd())
            self.assertIn("since", record)
            self.assertIsNotNone(slot)
        self.assertIsNone(buildlock.holder())
        self.assertNotIn(buildlock.TOKEN_VARIABLE, os.environ)

    def test_released_on_exception(self):
        with self.assertRaises(ValueError):
            with buildlock.hold("x"):
                raise ValueError("boom")
        self.assertIsNone(buildlock.holder())
        with buildlock.hold("again", timeout=0):  # Not waiting at all: it is free.
            pass

    def test_timeout(self):
        with buildlock.hold("first"):
            child = self.child(
                "import buildlock\n"
                "try:\n"
                "    with buildlock.hold('second', timeout=0.3, poll=0.05): print('got it')\n"
                "except buildlock.SlotTimeout as e: print('timeout', e)\n")
            out, _ = child.communicate(timeout=20)
        self.assertIn("timeout The build slot stayed taken", out)
        self.assertIn("pid", out)
        self.assertIsNone(buildlock.holder())

    def test_a_second_taker_waits_then_gets_it_and_says_who_has_it(self):
        child = None
        with buildlock.hold("first", command="the first"):
            child = self.child(
                "import buildlock\n"
                "with buildlock.hold('second', poll=0.05): print('got it', flush=True)\n")
            time.sleep(0.5)
            self.assertIsNone(child.poll())  # Still waiting: no busy exit, nothing printed.
        out, _ = child.communicate(timeout=20)
        self.assertEqual(child.returncode, 0)
        self.assertIn("Waiting for the build slot, held by the first", out)
        self.assertIn("got it", out)

    def test_a_stale_lock_is_taken_over(self):
        self.lock.parent.mkdir(parents=True)
        self.lock.write_text(json.dumps({"pid": 999999, "command": "dead", "token": "old"}))
        self.assertIsNone(buildlock.holder())  # The text of a dead holder is ignored.
        with buildlock.hold("new", timeout=0):
            self.assertEqual(buildlock.holder()["purpose"], "new")

    def test_a_holder_killed_without_cleanup_frees_the_slot(self):
        child = self.child("import buildlock, os, time\n"
                           "with buildlock.hold('doomed'):\n"
                           "    print('held', flush=True); time.sleep(60)\n")
        self.assertEqual(child.stdout.readline().strip(), "held")
        self.assertEqual(buildlock.holder()["purpose"], "doomed")
        child.kill()
        child.wait()
        child.stdout.close()
        with buildlock.hold("after", timeout=5, poll=0.05):
            pass

    def test_two_racing_for_a_stale_lock_exactly_one_wins(self):
        self.lock.parent.mkdir(parents=True)
        self.lock.write_text(json.dumps({"pid": 999999, "command": "dead"}))
        start = time.time() + 1.0
        code = ("import buildlock, time\n"
                f"time.sleep(max(0, {start} - time.time()))\n"
                "try:\n"
                "    with buildlock.hold('racer', timeout=0):\n"
                "        print('won', flush=True); time.sleep(1.5)\n"
                "except buildlock.SlotTimeout: print('lost')\n")
        racers = [self.child(code) for _ in range(4)]
        results = sorted(r.communicate(timeout=30)[0].strip().splitlines()[-1] for r in racers)
        self.assertEqual(results, ["lost", "lost", "lost", "won"])


class ReentrancyTests(SlotCase):
    def test_a_child_of_the_holder_does_not_deadlock(self):
        with buildlock.hold("outer"):
            child = self.child("import buildlock\n"
                               "with buildlock.hold('inner', timeout=0):\n"
                               "    print('inside')\n", inherit=True)
            out, _ = child.communicate(timeout=20)
            self.assertEqual(out.strip(), "inside")
            self.assertEqual(buildlock.holder()["purpose"], "outer")  # Still the outer one's.
        self.assertIsNone(buildlock.holder())

    def test_the_same_process_may_nest(self):
        with buildlock.hold("outer"):
            with buildlock.hold("inner", timeout=0):
                pass
            self.assertEqual(buildlock.holder()["purpose"], "outer")  # The inner exit freed nothing.
        self.assertIsNone(buildlock.holder())

    def test_a_stale_token_in_the_environment_does_not_count(self):
        os.environ[buildlock.TOKEN_VARIABLE] = "left-over"
        self.lock.parent.mkdir(parents=True)
        self.lock.write_text(json.dumps({"token": "left-over"}))
        with buildlock.hold("real", timeout=0):  # Free, so it is taken for real.
            self.assertEqual(buildlock.holder()["purpose"], "real")
        self.assertIsNone(buildlock.holder())

    def test_a_stranger_with_the_wrong_token_waits(self):
        with buildlock.hold("outer"):
            child = self.child("import os, buildlock\n"
                               "os.environ[buildlock.TOKEN_VARIABLE] = 'someone else'\n"
                               "try:\n"
                               "    with buildlock.hold('x', timeout=0.2, poll=0.05): print('got it')\n"
                               "except buildlock.SlotTimeout: print('timeout')\n")
            self.assertEqual(child.communicate(timeout=20)[0].strip().splitlines()[-1], "timeout")


class CommandTests(SlotCase):
    def test_slot_when_free_and_when_held(self):
        free = self.mfg("slot")
        self.assertEqual(free.returncode, 0)
        self.assertIn("free", free.stdout)
        with buildlock.hold("some purpose", command="lake build X"):
            held = self.mfg("slot")
        self.assertEqual(held.returncode, 1)
        for text in ("lake build X", f"pid {os.getpid()}", "since", "some purpose"):
            self.assertIn(text, held.stdout)

    def test_with_slot_returns_the_exit_code_and_runs_in_the_callers_folder(self):
        elsewhere = Path(self.tmp.name) / "elsewhere"
        elsewhere.mkdir()
        done = self.mfg("with-slot", "--purpose", "p", "--", sys.executable, "-c",
                        "import os, sys; print(os.getcwd()); sys.exit(7)", cwd=elsewhere)
        self.assertEqual(done.returncode, 7)
        self.assertEqual(Path(done.stdout.strip()).resolve(), elsewhere.resolve())
        self.assertIsNone(buildlock.holder())  # Freed afterwards.

    def test_with_slot_holds_the_slot_while_the_command_runs(self):
        done = self.mfg("with-slot", "--purpose", "visible", "--", "python3", "-c",
                        "import sys; sys.path.insert(0, %r); import buildlock;"
                        "print(buildlock.holder()['purpose'])" % str(TOOLS))
        self.assertEqual(done.stdout.strip(), "visible")

    def test_with_slot_times_out_when_the_slot_stays_taken(self):
        with buildlock.hold("busy"):
            done = self.mfg("with-slot", "--timeout", "0.3", "--", "true")
        self.assertEqual(done.returncode, 75)
        self.assertIn("busy", done.stderr)

    def test_with_slot_without_a_command_is_refused(self):
        self.assertEqual(self.mfg("with-slot").returncode, 2)

    def test_with_slot_inside_the_holder_does_not_deadlock(self):
        with buildlock.hold("outer"):
            done = self.mfg("with-slot", "--timeout", "5", "--", "true", inherit=True)
        self.assertEqual(done.returncode, 0)

    def test_the_ps_snippet_sees_lake_but_not_with_slot_itself(self):
        # Documented: only `tools/mfg.py (land|delegate|check|coherence)` and lake match, so
        # `mfg.py slot` is the way to look, rather than that snippet.
        import re
        pattern = re.compile(r"land_batch.sh|bin/lake build|bin/lean |lean4mfg_export|"
                             r"tools/mfg.py (land|delegate|check|coherence)")
        self.assertFalse(pattern.search("python3 tools/mfg.py with-slot -- lake build X"))
        self.assertTrue(pattern.search("/x/.elan/toolchains/t/bin/lake build X"))


class LandingGuardTests(SlotCase):
    def test_a_landing_is_visible_and_other_commits_wait_for_it(self):
        root = Path(self.tmp.name) / "main"
        root.mkdir()
        with buildlock.hold("landing", landing=str(root.resolve())):
            held = self.mfg("slot")
            self.assertIn(f"landing on main of {root.resolve()}", held.stdout)
            with mock.patch.dict(os.environ):  # Seen from outside: no token, so it must wait.
                os.environ.pop(buildlock.TOKEN_VARIABLE)
                self.assertIsNotNone(buildlock.landing_of(root))
                self.assertIsNone(buildlock.landing_of(Path(self.tmp.name)))  # Another checkout.
                with self.assertRaises(buildlock.SlotTimeout):
                    buildlock.wait_for_landing(root, timeout=0.2, poll=0.05, say=quiet)
        buildlock.wait_for_landing(root, timeout=0)  # Over: no wait.

    def test_the_landing_process_and_its_children_are_not_held_up(self):
        root = Path(self.tmp.name) / "main"
        root.mkdir()
        with buildlock.hold("landing", landing=str(root.resolve())):
            buildlock.wait_for_landing(root, timeout=0)
            child = self.child("import buildlock, pathlib\n"
                               f"buildlock.wait_for_landing(pathlib.Path({str(root)!r}), timeout=0)\n"
                               "print('ok')\n", inherit=True)
            self.assertEqual(child.communicate(timeout=20)[0].strip(), "ok")

    def test_commit_records_waits_for_a_landing_on_its_checkout(self):
        root = Path(self.tmp.name) / "main"
        root.mkdir()
        calls = []
        with mock.patch.object(buildlock, "wait_for_landing", lambda r, **k: calls.append(r)), \
                mock.patch.object(mfg, "record_paths", return_value=([], [])):
            mfg.commit_records(root, "message")
        self.assertEqual(calls, [root])

    def test_a_landing_started_by_the_land_command_marks_main(self):
        seen, records = [], []

        def fake_land(root, task, branch):
            seen.append(buildlock.holder())
            records.append(records_mine())
            return 0

        cleaned, removed = [], []
        # A successful `land` then cleans merged worktrees' builds: never the real ones from a test.
        with mock.patch.object(mfg, "land", fake_land), \
                mock.patch.object(mfg, "tidy_after", lambda *a, **k: cleaned.append(a)), \
                mock.patch.object(mfg, "remove_landed", lambda *a, **k: removed.append(a) or []), \
                mock.patch.object(mfg, "remove_landed_clones", lambda *a, **k: []), \
                mock.patch.object(mfg, "early_refusal", lambda *a, **k: False), \
                mock.patch.object(sys, "argv", ["mfg.py", "land", "--branch", "b"]):
            self.assertEqual(mfg.main(), 0)
        self.assertEqual(len(cleaned), 1)
        self.assertEqual(removed, [(mfg.REPO, ["b"])])
        self.assertEqual(seen[0]["landing"], str(mfg.REPO.resolve()))
        self.assertEqual(records, [True])  # And it holds the records lock for its whole run.
        self.assertIsNone(buildlock.holder())
        self.assertIsNone(buildlock.holder(kind="records"))


def records_mine() -> bool:
    return buildlock.mine(buildlock.holder(kind="records"), "records")


class LandingLocksTests(SlotCase):
    """A landing holds the build slot and the records lock while it runs, and neither while it
    only waits for the slot, so that audits are recorded meanwhile."""

    def landing_thread(self, said, **kwargs):
        import threading
        state = {"in": threading.Event(), "leave": threading.Event(), "seen": None}

        def run():
            with buildlock.hold_for_landing("landing", "/main", poll=0.05, say=said.append, **kwargs):
                state["seen"] = (buildlock.holder(), buildlock.holder(kind="records"))
                state["in"].set()
                state["leave"].wait(20)
        thread = threading.Thread(target=run, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 20)
        self.addCleanup(state["leave"].set)
        return state

    def test_it_holds_both_and_marks_main(self):
        with buildlock.hold_for_landing("landing", "/main", say=quiet):
            self.assertEqual(buildlock.holder()["landing"], "/main")
            self.assertTrue(records_mine())
        self.assertIsNone(buildlock.holder())
        self.assertIsNone(buildlock.holder(kind="records"))

    def test_while_it_waits_for_the_slot_the_records_lock_is_free(self):
        release = Path(self.tmp.name) / "release"
        self.holding_child(release)
        said = []
        state = self.landing_thread(said)
        time.sleep(0.5)
        self.assertFalse(state["in"].is_set())
        self.assertIsNone(buildlock.holder(kind="records"))
        with buildlock.hold("an audit", kind="records", timeout=1, say=quiet):
            pass  # A recording command goes through while the landing waits.
        release.write_text("", encoding="utf-8")
        self.assertTrue(state["in"].wait(20))
        build, records = state["seen"]
        self.assertEqual(build["landing"], "/main")
        self.assertEqual(records["purpose"], "landing")

    def test_it_gives_the_slot_back_when_the_records_lock_stays_taken(self):
        slot, recorder = Path(self.tmp.name) / "slot", Path(self.tmp.name) / "recorder"
        self.holding_child(slot)
        said = []
        state = self.landing_thread(said, grace=0.3)
        time.sleep(0.3)  # The landing now waits for the slot, holding nothing.
        self.holding_child(recorder, kind="records")
        slot.write_text("", encoding="utf-8")
        deadline = time.monotonic() + 20
        while not any("gives the build slot back" in line for line in said):
            self.assertLess(time.monotonic(), deadline, said)
            time.sleep(0.05)
        self.assertFalse(state["in"].is_set())
        # Meanwhile the slot is free for the recorder, were it waiting for a rebuild.
        with buildlock.hold("the recorder's rebuild", timeout=5, poll=0.05, say=quiet):
            pass
        recorder.write_text("", encoding="utf-8")
        self.assertTrue(state["in"].wait(20))


class RecordingTests(SlotCase):
    """Commands that write review records hold the records lock from before their first write to
    after the commit, and so does a landing, which therefore neither runs while they write nor
    starts in between. A check, which holds only the build slot, doesn't hold them up."""

    def landing_child(self, root: Path, release: Path) -> subprocess.Popen:
        child = self.child(
            "import buildlock, pathlib, time\n"
            f"with buildlock.hold_for_landing('landing', {str(root.resolve())!r}):\n"
            "    print('ready', flush=True)\n"
            f"    while not pathlib.Path({str(release)!r}).exists():\n"
            "        time.sleep(0.05)\n")
        self.assertEqual(child.stdout.readline().strip(), "ready")
        self.addCleanup(child.stdout.close)
        self.addCleanup(child.wait)
        self.addCleanup(release.write_text, "", "utf-8")  # Runs first, so the child always ends.
        return child

    def test_record_audits_does_not_wait_for_a_check(self):
        release = Path(self.tmp.name) / "release"
        self.holding_child(release)  # The build slot, with no landing: a check or a build.
        seen = []
        with mock.patch.object(mfg, "_record_audits", lambda *a: seen.append(records_mine()) or 0):
            self.assertEqual(mfg.record_audits(Path(self.tmp.name), "claude", "w", []), 0)
        self.assertEqual(seen, [True])
        self.assertIsNotNone(buildlock.holder())  # The stranger still has the slot.
        self.assertIsNone(buildlock.holder(kind="records"))

    def test_two_recording_commands_take_turns(self):
        release = Path(self.tmp.name) / "release"
        self.holding_child(release, kind="records")
        with self.assertRaises(buildlock.SlotTimeout) as caught:
            with buildlock.hold("second", kind="records", timeout=0.2, poll=0.05, say=quiet):
                pass
        self.assertIn("records lock", str(caught.exception))

    def test_record_audits_writes_nothing_until_a_landing_is_over(self):
        import threading
        root = Path(self.tmp.name) / "main"
        root.mkdir()
        release = Path(self.tmp.name) / "release"
        self.landing_child(root, release)
        seen, done = [], threading.Event()

        def body(*args):
            seen.append(records_mine())
            return 0

        def run():
            with mock.patch.object(mfg, "_record_audits", body), mock.patch("builtins.print"):
                mfg.record_audits(root, "claude", "w", [])
            done.set()

        thread = threading.Thread(target=run)
        thread.start()
        self.assertFalse(done.wait(0.6))
        self.assertEqual(seen, [])  # Nothing was read or written during the landing.
        release.write_text("", encoding="utf-8")
        thread.join(20)
        self.assertTrue(done.is_set())
        self.assertEqual(seen, [True])  # It held the records lock while it recorded.
        self.assertIsNone(buildlock.holder(kind="records"))  # And let go afterwards.

    def test_record_audits_works_when_the_caller_already_holds_the_slot(self):
        seen = []
        with buildlock.hold("outer"), mock.patch.object(
                mfg, "_record_audits", lambda *a: seen.append(buildlock.mine(buildlock.holder())) or 0):
            self.assertEqual(mfg.record_audits(Path(self.tmp.name), "claude", "w", []), 0)
            self.assertIsNotNone(buildlock.holder())  # Still the outer holder's.
        self.assertEqual(seen, [True])
        self.assertIsNone(buildlock.holder())

    def test_the_single_audit_holds_the_slot_before_it_reads_anything(self):
        seen = []

        def fingerprint(root, note):
            seen.append(records_mine())
            return {"fingerprint": "f"}, {"note": None}

        args = mock.Mock(note="N", system="claude", worker="w", comparison="c", fingerprint="f",
                         no_pdf=True)
        with mock.patch.object(mfg, "fingerprint_of", fingerprint), \
                mock.patch.object(mfg, "audit_entry", return_value=(None, "refused")), \
                mock.patch.object(mfg, "run"), mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(mfg.audit(Path(self.tmp.name), args), 1)
        self.assertEqual(seen, [True])
        self.assertIsNone(buildlock.holder(kind="records"))

    def test_a_terminal_review_takes_the_slot_only_to_write(self):
        slot_during_prompt, slot_during_write = [], []
        record = {"part": "P", "chapter": "C", "title": "T", "fingerprint": "f",
                  "lean_declaration": "d"}
        note = mock.Mock(statement="s")

        def read(_prompt):
            slot_during_prompt.append(buildlock.holder(kind="records"))
            return "a"

        def approve(root, note_id, fingerprint, comment=""):
            slot_during_write.append(records_mine())

        with mock.patch.object(mfg, "compute", return_value=({"n": record}, 0, {"n": note}, 0, {})), \
                mock.patch.object(mfg.coherence, "human_queue", return_value=(["n"], [])), \
                mock.patch.object(mfg, "latest_verdict", return_value=""), \
                mock.patch.object(mfg, "record_approval", approve), \
                mock.patch.object(mfg, "refresh", return_value=0), \
                mock.patch.object(mfg, "commit_records"):
            mfg.review_session(Path(self.tmp.name), read=read, write=quiet)
        self.assertEqual(slot_during_prompt, [None])  # Not held while the person decides.
        self.assertEqual(slot_during_write, [True])


class DispatchAuditComputeTests(SlotCase):
    def dispatch(self, names, records):
        notes = {n: mock.Mock(front={"authored_by": ["claude"]}) for n in records}
        calls = []

        def compute(root):
            calls.append(root)
            return records, [], notes, {}, {}

        class Stop(Exception):
            pass

        with mock.patch.object(mfg.project, "load_notes", return_value=notes), \
                mock.patch.object(mfg.coherence, "author_families", return_value={"claude"}), \
                mock.patch.object(mfg, "audit_run_prompt", return_value="p"), \
                mock.patch.object(mfg, "audit_start_refusal", return_value=""), \
                mock.patch.object(mfg, "budget_refusal", return_value=""), \
                mock.patch.object(mfg.shutil, "which", return_value="/bin/codex"), \
                mock.patch.object(mfg, "tool_path", return_value=""), \
                mock.patch.object(mfg, "compute", compute), \
                mock.patch.object(mfg, "work_root", side_effect=Stop), \
                mock.patch("sys.stderr", io.StringIO()):
            try:
                mfg.dispatch_audit(Path(self.tmp.name), names)
            except Stop:
                pass
        return calls

    def test_the_fingerprints_are_computed_once_for_all_the_notes(self):
        records = {n: {"fingerprint": "f" + n} for n in "abc"}
        self.assertEqual(len(self.dispatch(list("abc"), records)), 1)

    def test_a_note_without_a_lean_statement_is_still_refused(self):
        with self.assertRaises(SystemExit):
            self.dispatch(["a"], {"a": {"fingerprint": ""}})


class CommandsThatDoNotBuildTests(SlotCase):
    def setUp(self):
        super().setUp()
        # No export files here: the refusal of an empty export has its own tests.
        patch = mock.patch.object(mfg, "empty_exports", lambda root: [])
        patch.start()
        self.addCleanup(patch.stop)

    def test_a_current_export_does_not_take_the_slot(self):
        root = Path(self.tmp.name) / "repo"
        root.mkdir()
        with mock.patch.object(mfg, "state_dir", return_value=root), \
                mock.patch.object(mfg.project, "input_hash", return_value="h"):
            (root / "inputs.sha").write_text("h")
            with mock.patch.object(buildlock, "hold", side_effect=AssertionError("took the slot")):
                mfg.ensure_current(root)

    def test_a_stale_export_rebuilds_holding_the_slot_and_looks_again_once_it_has_it(self):
        root = Path(self.tmp.name) / "repo"
        root.mkdir()
        held = []
        with mock.patch.object(mfg, "state_dir", return_value=root), \
                mock.patch.object(mfg.project, "input_hash", return_value="h"), \
                mock.patch.object(mfg, "build_all", lambda r: held.append(buildlock.holder())), \
                mock.patch.object(mfg, "export", lambda r, d: (root / "inputs.sha").write_text(d)):
            with contextlib.redirect_stdout(io.StringIO()):
                mfg.ensure_current(root)
                mfg.ensure_current(root)  # Now current, so nothing more.
        self.assertEqual(len(held), 1)
        self.assertEqual(held[0]["pid"], os.getpid())
        self.assertIsNone(buildlock.holder())


class QueueTests(SlotCase):
    """Waiters get the slot in turn, a landing first, so no one waits forever (2 December 2026)."""

    def waiter(self, name: str, log: Path, poll: float = 0.05, landing: str | None = None):
        child = self.child(
            "import buildlock, pathlib, time\n"
            f"with buildlock.hold({name!r}, poll={poll}, landing={landing!r}, say=lambda _: None):\n"
            f"    with open({str(log)!r}, 'a') as f: f.write({name!r} + '\\n')\n"
            "    time.sleep(0.3)\n")
        self.addCleanup(child.stdout.close)
        return child

    def queued(self, n: int) -> None:
        deadline = time.monotonic() + 20
        while len(buildlock.waiting()) < n:
            self.assertLess(time.monotonic(), deadline, "the waiter never joined the queue")
            time.sleep(0.05)

    def order(self, log: Path, children) -> list[str]:
        for child in children:
            child.wait(timeout=30)
            self.assertEqual(child.returncode, 0)
        return log.read_text(encoding="utf-8").split()

    def test_waiters_get_the_slot_in_order_of_arrival(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", say=quiet):
            first = self.waiter("first", log)
            self.queued(1)
            second = self.waiter("second", log)
            self.queued(2)
            third = self.waiter("third", log)
            self.queued(3)
        self.assertEqual(self.order(log, [first, second, third]), ["first", "second", "third"])

    def test_a_landing_goes_before_everyone_already_waiting(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", say=quiet):
            audit = self.waiter("audit", log)
            self.queued(1)
            landing = self.waiter("landing", log, landing="/some/checkout")
            self.queued(2)
            self.assertTrue(buildlock.waiting()[0]["landing"])
        self.assertEqual(self.order(log, [audit, landing]), ["landing", "audit"])

    def test_a_newcomer_does_not_take_a_released_slot_from_a_waiter(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", say=quiet):
            slow = self.waiter("slow", log, poll=2.0)  # Asleep when the slot is released.
            self.queued(1)
        newcomer = self.waiter("newcomer", log)
        self.assertEqual(self.order(log, [slow, newcomer]), ["slow", "newcomer"])

    def test_a_dead_waiters_ticket_is_removed_and_holds_no_one_up(self):
        folder = buildlock.queue_dir(self.lock)
        folder.mkdir(parents=True)
        (folder / "0-00000000000000000001-999999-dead").write_text("{}")  # No one locks it.
        self.assertEqual(buildlock.waiting(), [])
        self.assertEqual(list(folder.iterdir()), [])
        with buildlock.hold("after", timeout=0, say=quiet):
            pass

    def test_a_killed_waiter_leaves_the_line(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", say=quiet):
            doomed = self.waiter("doomed", log)
            self.queued(1)
            after = self.waiter("after", log)
            self.queued(2)
            doomed.kill()
            doomed.wait()
        self.assertEqual(self.order(log, [after]), ["after"])

    def test_giving_up_leaves_no_ticket(self):
        with buildlock.hold("holder", say=quiet):
            child = self.child("import buildlock\n"
                               "try:\n"
                               "    with buildlock.hold('impatient', timeout=0.3, poll=0.05): pass\n"
                               "except buildlock.SlotTimeout: print('gave up')\n")
            out, _ = child.communicate(timeout=20)
            self.assertIn("gave up", out)
            self.assertEqual(buildlock.waiting(), [])

    def test_a_free_slot_with_no_queue_is_taken_without_a_ticket(self):
        with buildlock.hold("alone", timeout=0, say=quiet):
            self.assertFalse(buildlock.queue_dir(self.lock).exists())

    def test_slot_lists_the_waiters_in_order(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", say=quiet):
            audit = self.waiter("audit", log)
            self.queued(1)
            landing = self.waiter("landing", log, landing="/some/checkout")
            self.queued(2)
            out = self.mfg("slot").stdout
        self.order(log, [audit, landing])
        self.assertIn("Waiting for the build slot, in order:", out)
        first = next(line for line in out.splitlines() if line.startswith("  1. "))
        self.assertIn("(landing)", first)

    def test_after_a_landing_one_other_waiter_goes_before_the_next_landing(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", landing="/some/checkout", say=quiet):
            audit = self.waiter("audit", log)
            self.queued(1)
            first = self.waiter("landing-1", log, landing="/some/checkout")
            self.queued(2)
            second = self.waiter("landing-2", log, landing="/some/checkout")
            self.queued(3)
            build = self.waiter("build", log)
            self.queued(4)
            self.assertFalse(buildlock.waiting()[0].get("landing"))  # `slot` shows the real order.
        self.assertEqual(self.order(log, [audit, first, second, build]),
                         ["audit", "landing-1", "build", "landing-2"])

    def test_after_other_work_a_landing_still_goes_first(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("a landing", landing="/some/checkout", say=quiet):
            pass
        with buildlock.hold("holder", say=quiet):
            audit = self.waiter("audit", log)
            self.queued(1)
            landing = self.waiter("landing", log, landing="/some/checkout")
            self.queued(2)
        self.assertEqual(self.order(log, [audit, landing]), ["landing", "audit"])

    def test_landings_alone_dont_wait_for_anyone(self):
        log = Path(self.tmp.name) / "order"
        with buildlock.hold("holder", landing="/some/checkout", say=quiet):
            first = self.waiter("landing-1", log, landing="/some/checkout")
            self.queued(1)
            second = self.waiter("landing-2", log, landing="/some/checkout")
            self.queued(2)
        self.assertEqual(self.order(log, [first, second]), ["landing-1", "landing-2"])


if __name__ == "__main__":
    unittest.main()


class OutOfReachTests(SlotCase):
    """A sandboxed worker can't open a lock file outside its clone."""

    def test_a_lock_file_that_cant_be_opened_doesnt_stop_the_work(self):
        said = []
        with mock.patch.object(buildlock, "_open", side_effect=PermissionError(1, "not permitted")):
            with buildlock.hold("check", say=said.append) as slot:
                self.assertIsNone(slot.fd)
            self.assertIsNone(buildlock.holder())
        self.assertEqual(len(said), 1)
        self.assertIn("going ahead without it", said[0])
        self.assertFalse(self.lock.exists())

    def test_a_required_slot_that_cant_be_reached_is_refused(self):
        said = []
        with mock.patch.object(buildlock, "_open", side_effect=PermissionError(1, "not permitted")):
            with self.assertRaises(buildlock.SlotUnreachable):
                with buildlock.hold("check", say=said.append, require=True):
                    self.fail("went ahead without the slot")
        self.assertEqual(said, [])

    def run_main(self, *argv) -> tuple[int, str]:
        err = io.StringIO()
        with mock.patch.object(sys, "argv", ["mfg.py", *argv]), \
                contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            code = mfg.main()
        return code, err.getvalue()

    def test_check_and_full_replay_refuse_without_the_slot(self):
        for command, body in (("check", "check"), ("full-replay", "full_replay")):
            with self.subTest(command), \
                    mock.patch.object(buildlock, "_open",
                                      side_effect=PermissionError(1, "not permitted")), \
                    mock.patch.object(mfg, body) as work, \
                    mock.patch.object(mfg, "room_to_build", return_value=True):
                code, said = self.run_main(command)
            self.assertEqual(code, 75)
            work.assert_not_called()
            self.assertIn("needs the build slot", said)
            self.assertIn("check_axioms", said)
            self.assertIn("leaves the full check to the landing", said)

    def test_check_refuses_without_room_to_build(self):
        with mock.patch.object(mfg, "check") as work, \
                mock.patch.object(mfg, "room_to_build", return_value=False) as room:
            code, _ = self.run_main("check")
        self.assertEqual(code, 75)
        room.assert_called_once()
        work.assert_not_called()
        self.assertIsNone(buildlock.holder())

    def test_check_runs_under_the_slot_with_room(self):
        seen = []
        with mock.patch.object(mfg, "check",
                               side_effect=lambda *_: seen.append(buildlock.holder()) or 0), \
                mock.patch.object(mfg, "room_to_build", return_value=True):
            code, _ = self.run_main("check")
        self.assertEqual(code, 0)
        self.assertEqual(seen[0]["purpose"], "mfg.py check")

    def test_a_targeted_build_still_goes_ahead_without_the_slot(self):
        unreachable = PermissionError(1, "not permitted")
        with mock.patch.object(buildlock, "_open", side_effect=unreachable), \
                mock.patch.object(mfg, "room_to_build", return_value=True), \
                mock.patch.object(mfg, "ensure_store"), \
                mock.patch.object(mfg, "with_artifact_cache", side_effect=lambda env, _: env), \
                mock.patch.object(mfg, "tidy_after"):
            code, _ = self.run_main("with-slot", "--purpose", "one module", "--",
                                    sys.executable, "-c", "import sys; sys.exit(7)")
        self.assertEqual(code, 7)  # The command ran, without the slot.


SLEEP = [sys.executable, "-c", "import time; time.sleep(60)"]


class LightPlaceTests(SlotCase):
    """A build known to be small holds the light place, beside the build slot's holder."""

    def setUp(self):
        super().setUp()
        self.release = Path(self.tmp.name) / "release"
        self.elsewhere = Path(self.tmp.name) / "elsewhere"
        self.elsewhere.mkdir()
        patch = mock.patch.object(buildlock, "available_gb", return_value=30.0)
        patch.start()
        self.addCleanup(patch.stop)

    def light(self, command, **options):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = mfg.with_slot(["--", *command], "light test", options.pop("timeout", None),
                                 light=True, **options)
        return code, out.getvalue()

    def test_the_locks_are_separate_files_beside_the_build_lock(self):
        self.assertEqual(buildlock.lock_path("light"), self.lock.with_name("light.lock"))
        self.assertEqual(buildlock.lock_path("records"), self.lock.with_name("records.lock"))
        with buildlock.hold("a", kind="light"), buildlock.hold("b", kind="records"):
            self.assertIsNone(buildlock.holder())
            self.assertEqual(buildlock.holder(kind="light")["purpose"], "a")
            self.assertEqual(buildlock.holder(kind="records")["purpose"], "b")

    def test_a_light_build_runs_beside_the_slots_holder(self):
        self.holding_child(self.release, cwd=self.elsewhere)
        code, _ = self.light([sys.executable, "-c", "raise SystemExit(7)"])
        self.assertEqual(code, 7)
        self.assertIsNotNone(buildlock.holder())  # The stranger kept the slot throughout.

    def test_no_more_light_builds_than_places(self):
        for _ in range(buildlock.LIGHT_PLACES):
            self.holding_child(self.release, kind="light", cwd=self.elsewhere)
        self.assertEqual(len(buildlock.holders(kind="light")), buildlock.LIGHT_PLACES)
        code, said = self.light([sys.executable, "-c", "pass"], timeout=0.2)
        self.assertEqual(code, 75)
        self.assertIn("light build place", said)

    def test_light_builds_run_beside_each_other(self):
        self.holding_child(self.release, kind="light", cwd=self.elsewhere)
        with mock.patch.object(mfg, "LIGHT_SETTLE_SECONDS", 0.0):
            code, _ = self.light([sys.executable, "-c", "raise SystemExit(7)"])
        self.assertEqual(code, 7)
        self.assertEqual(len(buildlock.holders(kind="light")), 1)  # The stranger kept its place.

    def test_a_light_build_waits_while_an_earlier_one_starts(self):
        self.holding_child(self.release, kind="light", cwd=self.elsewhere)
        with mock.patch.object(mfg, "LIGHT_POLL_SECONDS", 0.01):
            code, said = self.light([sys.executable, "-c", "pass"], timeout=0.2)
        self.assertEqual(code, 75)
        self.assertIn("its memory isn't counted yet", said)

    def test_two_light_builds_never_share_a_checkout(self):
        self.holding_child(self.release, kind="light", cwd=os.getcwd())
        with mock.patch.object(mfg, "LIGHT_POLL_SECONDS", 0.01), \
                mock.patch.object(mfg, "LIGHT_SETTLE_SECONDS", 0.0):
            code, said = self.light([sys.executable, "-c", "pass"], timeout=0.2)
        self.assertEqual(code, 75)
        self.assertIn("another light build works in this checkout", said)

    def test_the_later_of_two_light_builds_is_the_one_that_waits(self):
        mine = {"token": "a", "at": 100.0, "pid": 1, "cwd": os.getcwd()}
        later = {"token": "b", "at": 100.5, "pid": 2, "cwd": os.getcwd()}
        with mock.patch.object(buildlock, "holders", return_value=[mine, later]), \
                mock.patch.object(buildlock, "holder", return_value=None):
            self.assertEqual(mfg.light_wait(mine), ("", ""))
            self.assertEqual(mfg.light_wait(later)[0], "checkout")

    def test_in_the_holders_own_checkout_it_waits_for_the_slot(self):
        self.holding_child(self.release, cwd=os.getcwd())
        code, said = self.light([sys.executable, "-c", "pass"], timeout=0.2)
        self.assertEqual(code, 75)
        self.assertIn("works in this checkout", said)
        self.assertIsNone(buildlock.holder(kind="light"))

    def test_once_the_holder_in_its_checkout_is_done_it_runs_as_a_light_build(self):
        self.holding_child(self.release, cwd=os.getcwd())
        threading.Timer(0.3, self.release.touch).start()
        joined = []
        join = buildlock._Ticket.join
        with mock.patch.object(mfg, "LIGHT_POLL_SECONDS", 0.01), \
                mock.patch.object(buildlock._Ticket, "join",
                                  classmethod(lambda cls, lock, **k: joined.append(lock) or join(lock, **k))):
            code, said = self.light([sys.executable, "-c", "raise SystemExit(7)"], timeout=20)
        self.assertEqual(code, 7)
        self.assertIn("It starts as a light build once that one is done", said)
        self.assertNotIn(self.lock, joined)  # It never joined the line for the build slot.

    def test_a_holder_that_takes_the_slot_in_its_checkout_later_is_waited_for_too(self):
        mine = {"token": "a", "at": 100.0, "pid": 1, "cwd": os.getcwd()}
        heavy = {"token": "h", "pid": 2, "cwd": os.getcwd()}
        with mock.patch.object(buildlock, "holders", return_value=[mine]), \
                mock.patch.object(buildlock, "holder", return_value=heavy):
            self.assertEqual(mfg.light_wait(mine)[0], "slot")

    def test_inside_the_slots_holder_nothing_more_is_taken(self):
        with buildlock.hold("outer"):
            with buildlock.hold("inner", kind="light"), buildlock.hold("inner", kind="records"):
                self.assertIsNone(buildlock.holder(kind="light"))
                self.assertIsNone(buildlock.holder(kind="records"))
            self.assertEqual(self.light([sys.executable, "-c", "pass"])[0], 0)

    def test_it_waits_for_memory_before_it_starts(self):
        readings = iter([3.0, 3.0, 30.0])
        with mock.patch.object(buildlock, "available_gb", lambda: next(readings, 30.0)), \
                mock.patch.object(mfg, "LIGHT_POLL_SECONDS", 0.01):
            code, said = self.light([sys.executable, "-c", "pass"])
        self.assertEqual(code, 0)
        self.assertIn("Waiting: 3.0 GB of memory is available", said)

    def test_it_gives_up_waiting_for_memory_at_the_timeout(self):
        with mock.patch.object(buildlock, "available_gb", return_value=3.0), \
                mock.patch.object(mfg, "LIGHT_POLL_SECONDS", 0.01):
            code, said = self.light([sys.executable, "-c", "pass"], timeout=0.1)
        self.assertEqual(code, 75)
        self.assertIsNone(buildlock.holder(kind="light"))

    def test_a_build_that_runs_long_is_stopped(self):
        err = io.StringIO()
        started = time.monotonic()
        with contextlib.redirect_stderr(err):
            code = mfg.run_light(SLEEP, dict(os.environ), limit=0.2, available=lambda: 30.0,
                                 poll=0.05)
        self.assertEqual(code, 124)
        self.assertLess(time.monotonic() - started, 20)
        self.assertIn("without --light", err.getvalue())

    def test_a_build_that_uses_up_memory_is_stopped(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = mfg.run_light(SLEEP, dict(os.environ), limit=600, available=lambda: 1.5,
                                 poll=0.05)
        self.assertEqual(code, 75)
        self.assertIn("1.5 GB", err.getvalue())

    def test_stopping_reaches_the_builds_own_children(self):
        marker = Path(self.tmp.name) / "grandchild.pid"
        parent = [sys.executable, "-c",
                  "import subprocess, sys, time, pathlib\n"
                  "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
                  f"pathlib.Path({str(marker)!r}).write_text(str(child.pid))\n"
                  "time.sleep(60)\n"]

        def available():
            return 1.0 if marker.exists() else 30.0

        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(mfg.run_light(parent, dict(os.environ), 600, available, 0.05), 75)
        pid = int(marker.read_text())
        for _ in range(100):
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        else:
            self.fail("the build's child outlived it")

    def test_unknown_memory_stops_nothing(self):
        code = mfg.run_light([sys.executable, "-c", "pass"], dict(os.environ), 600,
                             lambda: None, 0.05)
        self.assertEqual(code, 0)

    def test_light_and_records_together_are_refused(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(mfg.with_slot(["--", "true"], "", None, light=True, records=True), 2)

    def test_with_slot_records_runs_beside_a_check_and_waits_for_a_recorder(self):
        self.holding_child(self.release, cwd=self.elsewhere)
        self.assertEqual(self.mfg("with-slot", "--records", "--", sys.executable, "-c",
                                  "raise SystemExit(3)").returncode, 3)
        other = Path(self.tmp.name) / "release2"
        self.holding_child(other, kind="records")
        waited = self.mfg("with-slot", "--records", "--timeout", "0.2", "--", "true")
        self.assertEqual(waited.returncode, 75)

    def test_slot_names_the_other_holders_and_its_status_is_the_build_slots(self):
        with buildlock.hold("small", kind="light"), buildlock.hold("merge", kind="records"):
            shown = self.mfg("slot")
        self.assertEqual(shown.returncode, 0)
        self.assertIn("The build slot is free", shown.stdout)
        self.assertIn("The light build place is held by", shown.stdout)
        self.assertIn("The records lock is held by", shown.stdout)

    def test_available_memory_is_a_number_or_unknown(self):
        self.addCleanup(mock.patch.stopall)
        mock.patch.stopall()
        value = buildlock.available_gb()
        self.assertTrue(value is None or value > 0)
