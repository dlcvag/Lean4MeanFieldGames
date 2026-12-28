"""Guards before a build starts, seeding for clones, and the state block at a landing. No Lean is
compiled, and nothing outside a temporary folder is touched."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import mfg  # noqa: E402


def git(folder, *args):
    return subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True,
                          check=True).stdout.strip()


class Case(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        # A test's own lock, so that no guard here can tidy or wait on the real machine.
        patch = mock.patch.dict(os.environ, {mfg.buildlock.PATH_VARIABLE: str(self.base / "build.lock")})
        patch.start()
        self.addCleanup(patch.stop)
        self.said = []


class DiskTests(Case):
    def room(self, *sizes):
        left = iter(sizes)
        return mfg.room_to_build(self.base, say=self.said.append, free=lambda: next(left))

    def test_enough_disk_lets_a_build_start_and_says_nothing(self):
        self.assertTrue(self.room(mfg.DISK_FLOOR_GB + 1))
        self.assertEqual(self.said, [])

    def test_too_little_disk_refuses_and_says_what_to_do(self):
        self.assertFalse(self.room(3.0, 3.0))
        self.assertIn("tidying first", self.said[0])
        self.assertIn("Refused: 3.0 GB of disk is free after tidying", self.said[1])
        self.assertIn("tidy --dry-run", self.said[1])

    def test_a_tidy_that_frees_enough_lets_it_start(self):
        self.assertTrue(self.room(3.0, 40.0))
        self.assertEqual(len(self.said), 1)

    def test_an_unknown_amount_never_refuses(self):
        self.assertTrue(self.room(None))

    def test_under_a_tests_lock_the_real_disk_is_not_read(self):
        with mock.patch.object(mfg, "free_disk_gb", return_value=1.0) as free:
            self.assertTrue(mfg.room_to_build(self.base, say=self.said.append))
            free.assert_not_called()
            os.environ.pop(mfg.buildlock.PATH_VARIABLE)  # As outside a test; `setUp` restores it.
            with mock.patch.object(mfg, "tidy"):
                self.assertFalse(mfg.room_to_build(self.base, say=self.said.append))

    def test_under_a_tests_lock_the_real_project_is_never_tidied(self):
        with mock.patch.object(mfg, "tidy") as tidy:
            self.room(3.0, 3.0)
        tidy.assert_not_called()

    def test_free_disk_is_read_for_a_folder_that_does_not_exist_yet(self):
        self.assertGreater(mfg.free_disk_gb(self.base / "not" / "yet"), 0)

    def test_with_slot_refuses_a_build_and_not_a_records_command(self):
        with mock.patch.object(mfg, "room_to_build", lambda *a, **k: False), \
                mock.patch.object(mfg, "wait_for_memory", lambda *a, **k: None):
            self.assertEqual(mfg.with_slot(["--", "true"], "", 5), 75)
            self.assertEqual(mfg.with_slot(["--", "true"], "", 5, records=True), 0)


class MemoryTests(Case):
    def wait(self, values, limit=5.0):
        left = iter(values)
        mfg.wait_for_memory(say=self.said.append, available=lambda: next(left), limit=limit, poll=0.01)

    def test_enough_memory_starts_at_once(self):
        self.wait([mfg.HEAVY_START_GB + 1])
        self.assertEqual(self.said, [])

    def test_it_waits_until_memory_is_available(self):
        self.wait([2.0, 2.0, 30.0])
        self.assertEqual(len(self.said), 1)
        self.assertIn("Waiting for memory", self.said[0])

    def test_it_never_waits_forever(self):
        self.wait([2.0] * 1000, limit=0.05)
        self.assertIn("going ahead", self.said[-1])

    def test_an_unknown_amount_starts_at_once(self):
        self.wait([None])
        self.assertEqual(self.said, [])


class CloneSeedTests(Case):
    def setUp(self):
        super().setUp()
        self.main = self.base / "main"
        (self.main / "lean" / "AnalysisBase").mkdir(parents=True)
        (self.main / "lean" / "AnalysisBase" / "Kept.lean").write_text("", encoding="utf-8")
        git(self.main, "init", "-q", "-b", "main")
        git(self.main, "config", "user.name", "tester")
        git(self.main, "config", "user.email", "t@example.com")
        (self.main / ".gitignore").write_text(".lake/\n", encoding="utf-8")
        git(self.main, "add", "-A")
        git(self.main, "commit", "-q", "-m", "first")
        built = self.main / ".lake" / "build" / "lib" / "lean" / "AnalysisBase"
        built.mkdir(parents=True)
        (built / "Kept.olean").write_text("compiled", encoding="utf-8")
        self.clone = self.base / "clone"
        git(self.base, "clone", "-q", str(self.main), str(self.clone))

    def test_a_clones_origin_is_the_checkout_it_came_from(self):
        self.assertEqual(mfg.clone_origin(self.clone).resolve(), self.main)
        self.assertIsNone(mfg.clone_origin(self.main))  # It has no origin.
        git(self.clone, "remote", "set-url", "origin", "https://example.com/x.git")
        self.assertIsNone(mfg.clone_origin(self.clone))

    def test_a_new_clone_gets_its_origins_compiled_lean(self):
        self.assertTrue(mfg.seed_from_main(self.clone, say=self.said.append))
        self.assertTrue((self.clone / ".lake/build/lib/lean/AnalysisBase/Kept.olean").is_file())
        self.assertFalse(mfg.seed_from_main(self.clone, say=self.said.append))  # Once only.

    def test_the_push_address_of_a_delegated_clone_does_not_matter(self):
        git(self.clone, "remote", "set-url", "--push", "origin", "no-push")
        self.assertEqual(mfg.clone_origin(self.clone).resolve(), self.main)

    def test_seeding_at_once_happens_only_when_the_slot_is_free(self):
        with mfg.buildlock.hold("someone else", say=lambda _t: None):
            env = dict(os.environ)
            for _, variable, _ in mfg.buildlock.KINDS.values():
                env.pop(variable, None)
            done = subprocess.run(
                [sys.executable, "-c", "import sys; sys.path.insert(0, %r)\nimport mfg, pathlib\n"
                 "print(mfg.seed_if_slot_free(pathlib.Path(%r), say=lambda t: None))"
                 % (str(TOOLS), str(self.clone))], env=env, capture_output=True, text=True)
        self.assertEqual(done.stdout.strip(), "False", done.stderr)
        self.assertFalse((self.clone / ".lake/build/lib").exists())
        self.assertTrue(mfg.seed_if_slot_free(self.clone, say=self.said.append))


class StateBlockTests(Case):
    def test_a_changed_block_is_named_for_the_landings_commit(self):
        (self.base / "AGENTS.md").write_text("old\n", encoding="utf-8")

        def rewrite(root, write=False, check=False):
            (root / "AGENTS.md").write_text("new\n", encoding="utf-8")
            return 0
        with mock.patch.object(mfg.state, "run", rewrite):
            self.assertEqual(mfg.state_block(self.base), ("AGENTS.md",))
            self.assertEqual(mfg.state_block(self.base), ())  # Unchanged the second time.

    def test_a_tree_without_the_block_lands_all_the_same(self):
        self.assertEqual(mfg.state_block(self.base), ())  # No AGENTS.md at all.
        (self.base / "AGENTS.md").write_text("no markers\n", encoding="utf-8")
        with mock.patch.object(mfg.state, "run", mock.Mock(side_effect=ValueError("no markers"))):
            self.assertEqual(mfg.state_block(self.base), ())


class OpenWorktreesTests(Case):
    def test_only_worktrees_whose_work_is_not_on_main_count(self):
        root = self.base / "repo"
        root.mkdir()
        git(root, "init", "-q", "-b", "main")
        git(root, "config", "user.name", "tester")
        git(root, "config", "user.email", "t@example.com")
        (root / "a.txt").write_text("a\n", encoding="utf-8")
        git(root, "add", "-A")
        git(root, "commit", "-q", "-m", "first")
        git(root, "worktree", "add", "-q", "-b", "fresh", str(self.base / "fresh"), "main")
        open_ = self.base / "open"
        git(root, "worktree", "add", "-q", "-b", "open", str(open_), "main")
        (open_ / "b.txt").write_text("b\n", encoding="utf-8")
        git(open_, "add", "-A")
        git(open_, "commit", "-q", "-m", "work")
        self.assertEqual(mfg.open_worktrees(root), ["open"])


class ToolsForTests(Case):
    """A queue job in a branch's worktree runs main's tools when the Lean checkers are the same."""

    def setUp(self):
        super().setUp()
        self.main = self.base / "main"
        (self.main / "tools" / "lean").mkdir(parents=True)
        (self.main / "tools" / "lean" / "Check.lean").write_text("-- v1\n", encoding="utf-8")
        (self.main / "tools" / "mfg.py").write_text("# main's\n", encoding="utf-8")
        git(self.main, "init", "-q", "-b", "main")
        git(self.main, "config", "user.name", "tester")
        git(self.main, "config", "user.email", "t@example.com")
        git(self.main, "add", "-A")
        git(self.main, "commit", "-q", "-m", "first")
        self.branch = self.base / "branch"
        git(self.main, "worktree", "add", "-q", "-b", "proof/x", str(self.branch), "main")

    def tools(self, folder):
        return mfg.tools_for(folder, here=self.main)

    def test_the_same_checkers_run_mains_tools_on_the_branch(self):
        command = self.tools(self.branch)
        self.assertEqual(command[:2], ["/usr/bin/env", f"MFG_ROOT={self.branch}"])
        self.assertEqual(command[-1], str(self.main / "tools" / "mfg.py"))

    def test_main_runs_its_own_tools_plainly(self):
        self.assertEqual(self.tools(self.main), [sys.executable, str(self.main / "tools" / "mfg.py")])

    def test_different_checkers_run_the_branchs_own_tools(self):
        own = [sys.executable, str(self.branch / "tools" / "mfg.py")]
        (self.branch / "tools" / "lean" / "Check.lean").write_text("-- v2\n", encoding="utf-8")
        self.assertEqual(self.tools(self.branch), own)  # Changed, and not yet committed.
        git(self.branch, "commit", "-q", "-am", "new checker")
        self.assertEqual(self.tools(self.branch), own)

    def test_a_folder_that_is_no_checkout_runs_its_own_tools(self):
        other = self.base / "other"
        other.mkdir()
        self.assertEqual(self.tools(other), [sys.executable, str(other / "tools" / "mfg.py")])

    def test_mfg_root_names_the_project_the_tools_work_on(self):
        code = "import sys; sys.path.insert(0, %r); import mfg; print(mfg.REPO)" % str(TOOLS)
        env = dict(os.environ, MFG_ROOT=str(self.branch))
        done = subprocess.run([sys.executable, "-c", code], env=env, capture_output=True, text=True)
        self.assertEqual(done.stdout.strip(), str(self.branch))
        env.pop("MFG_ROOT")
        done = subprocess.run([sys.executable, "-c", code], env=env, capture_output=True, text=True)
        self.assertEqual(done.stdout.strip(), str(TOOLS.parent))


class RefusalCodeTests(Case):
    def refusal(self, problems):
        with mock.patch.object(mfg, "landing_precheck", lambda *a, **k: problems), \
                mock.patch.object(mfg.subprocess, "run", lambda *a, **k: mock.Mock(returncode=0, stdout="")), \
                mock.patch.object(sys, "stderr", mock.Mock()):
            return mfg.early_refusal(self.base, [], ["proof/x"])

    def test_no_problem_lets_the_landing_go_on(self):
        self.assertEqual(self.refusal([]), 0)

    def test_uncommitted_files_alone_are_a_refusal_that_passes(self):
        self.assertEqual(self.refusal(["main has uncommitted changes to tracked files: ['x']"]),
                         mfg.workqueue.TRANSIENT_EXIT)

    def test_anything_else_is_a_plain_refusal(self):
        self.assertEqual(self.refusal(["proof/x doesn't merge cleanly with main: ['a']"]), 1)
        self.assertEqual(self.refusal(["main has uncommitted changes to tracked files: ['x']",
                                       "proof/x has nothing to land"]), 1)


class MainNotReadyTests(Case):
    def repo(self):
        root = self.base / "repo"
        root.mkdir()
        git(root, "init", "-q", "-b", "main")
        git(root, "config", "user.name", "tester")
        git(root, "config", "user.email", "t@example.com")
        (root / "a.txt").write_text("a\n", encoding="utf-8")
        git(root, "add", "-A")
        git(root, "commit", "-q", "-m", "first")
        return root

    def test_uncommitted_files_on_main_are_a_refusal_the_queue_tries_again(self):
        self.assertEqual(mfg.main_not_ready(self.repo()), mfg.workqueue.TRANSIENT_EXIT)

    def test_main_not_checked_out_is_a_plain_refusal(self):
        root = self.repo()
        git(root, "switch", "-q", "-c", "elsewhere")
        self.assertEqual(mfg.main_not_ready(root), 1)


if __name__ == "__main__":
    unittest.main()
