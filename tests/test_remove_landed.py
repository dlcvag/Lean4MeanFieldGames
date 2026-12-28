"""After a landing, `remove_landed` deletes the merged branch and its worktree, and nothing else."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import mfg  # noqa: E402


def git(folder, *args):
    return subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True,
                          check=True).stdout.strip()


def own_lock(case):
    """Give a test its own build lock. With the variable set, `tidy` leaves the machine's real
    artifact caches and declaration indexes alone. Without it, three tests of `tidy` counted the
    real indexes that had passed their age limit, and one deleted them (26 December 2026)."""
    patch = mock.patch.dict(os.environ,
                            {mfg.buildlock.PATH_VARIABLE: str(case.base / "build.lock")})
    patch.start()
    case.addCleanup(patch.stop)


class RemoveLandedTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        own_lock(self)
        self.root = self.base / "repo"
        self.root.mkdir()
        git(self.root, "init", "-q", "-b", "main")
        git(self.root, "config", "user.name", "tester")
        git(self.root, "config", "user.email", "t@example.com")
        (self.root / "a.txt").write_text("a\n", encoding="utf-8")
        git(self.root, "add", "a.txt")
        git(self.root, "commit", "-q", "-m", "first")
        self.said = []
        # Some process elsewhere, so that "in use" can be told. Never the real `lsof`, which is slow.
        self.busy = ["/somewhere/else"]
        patch = mock.patch.object(mfg, "folders_in_use", lambda: self.busy)
        patch.start()
        self.addCleanup(patch.stop)

    def branch(self, name, merge=True, worktree=True):
        """A branch with one commit, in its own worktree, merged into main if asked."""
        folder = self.base / name.replace("/", "-")
        if worktree:
            git(self.root, "worktree", "add", "-q", "-b", name, str(folder), "main")
            where = folder
        else:
            git(self.root, "checkout", "-q", "-b", name)
            where = self.root
        (where / f"{folder.name}.txt").write_text("x\n", encoding="utf-8")
        git(where, "add", "-A")
        git(where, "commit", "-q", "-m", name)
        if not worktree:
            git(self.root, "checkout", "-q", "main")
        if merge:
            git(self.root, "merge", "-q", "--no-ff", "-m", f"Merge branch {name}", name)
        return folder

    def branches(self):
        return git(self.root, "branch", "--format=%(refname:short)").split()

    def remove(self, *names):
        return mfg.remove_landed(self.root, list(names), say=self.said.append)

    def test_a_landed_branch_and_its_worktree_go(self):
        folder = self.branch("proof/x")
        (folder / ".lake").mkdir()  # Ignored build files don't keep it.
        (self.root / ".git" / "info" / "exclude").write_text(".lake\n", encoding="utf-8")
        self.assertEqual(self.remove("proof/x"), ["proof/x"])
        self.assertFalse(folder.exists())
        self.assertEqual(self.branches(), ["main"])
        self.assertEqual(len(mfg.worktrees(self.root)), 1)

    def test_a_branch_with_no_worktree_goes(self):
        self.branch("proof/y", worktree=False)
        self.assertEqual(self.remove("proof/y"), ["proof/y"])
        self.assertEqual(self.branches(), ["main"])

    def test_an_unmerged_branch_stays(self):
        folder = self.branch("proof/z", merge=False)
        self.assertEqual(self.remove("proof/z"), [])
        self.assertTrue(folder.exists())
        self.assertIn("proof/z", self.branches())
        self.assertIn("main doesn't contain it", self.said[0])

    def test_uncommitted_or_untracked_work_keeps_the_worktree_and_branch(self):
        folder = self.branch("proof/dirty")
        (folder / "new.txt").write_text("unsaved\n", encoding="utf-8")
        self.assertEqual(self.remove("proof/dirty"), [])
        self.assertTrue((folder / "new.txt").exists())
        self.assertIn("proof/dirty", self.branches())
        self.assertIn("uncommitted or untracked", self.said[0])

    def test_a_worktree_a_process_works_in_stays(self):
        folder = self.branch("proof/busy")
        self.busy = [str(folder / "lean")]
        self.assertEqual(self.remove("proof/busy"), [])
        self.assertTrue(folder.exists())
        self.assertIn("proof/busy", self.branches())
        self.assertIn("a process works in it", self.said[0])

    def test_nothing_is_removed_when_use_cannot_be_told(self):
        folder = self.branch("proof/unknown")
        self.busy = []
        self.assertEqual(self.remove("proof/unknown"), [])
        self.assertTrue(folder.exists())
        self.assertIn("proof/unknown", self.branches())

    def test_main_and_missing_branches_are_ignored(self):
        self.assertEqual(self.remove("main", "work/NOT-HERE"), [])
        self.assertEqual(self.branches(), ["main"])
        self.assertEqual(self.said, [])

    def test_one_kept_branch_does_not_keep_the_others(self):
        kept = self.branch("proof/kept")
        gone = self.branch("proof/gone")
        (kept / "new.txt").write_text("unsaved\n", encoding="utf-8")
        self.assertEqual(self.remove("proof/kept", "proof/gone"), ["proof/gone"])
        self.assertTrue(kept.exists())
        self.assertFalse(gone.exists())


class RemoveLandedClonesTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        own_lock(self)
        self.root = self.base / "repo"
        self.root.mkdir()
        git(self.root, "init", "-q", "-b", "main")
        git(self.root, "config", "user.name", "tester")
        git(self.root, "config", "user.email", "t@example.com")
        (self.root / "tasks").mkdir()
        self.packet("T", ["T"])
        self.task("T", "done")
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "-m", "first")
        self.said = []
        self.busy = ["/somewhere/else"]
        for patch in (mock.patch.object(mfg, "folders_in_use", lambda: self.busy),
                      mock.patch.object(mfg, "delegated_workspace",
                                        lambda task: self.base / "clones" / task)):
            patch.start()
            self.addCleanup(patch.stop)

    def task(self, name, status):
        (self.root / "tasks" / f"{name}.toml").write_text(
            f'id = "{name}"\nstatus = "{status}"\n', encoding="utf-8")

    def packet(self, name, tasks):
        folder = self.root / "delegated" / name
        folder.mkdir(parents=True)
        names = ", ".join(f'"{t}"' for t in tasks)
        (folder / "packet.toml").write_text(f"tasks = [{names}]\n", encoding="utf-8")

    def clone(self, name="T", land=True):
        """A clone with one commit on `work/<name>`, merged into main if asked."""
        folder = self.base / "clones" / name
        folder.parent.mkdir(exist_ok=True)
        git(self.base, "clone", "-q", str(self.root), str(folder))
        git(folder, "config", "user.name", "tester")
        git(folder, "config", "user.email", "t@example.com")
        git(folder, "checkout", "-q", "-b", f"work/{name}")
        (folder / "proof.txt").write_text("x\n", encoding="utf-8")
        git(folder, "add", "-A")
        git(folder, "commit", "-q", "-m", "work")
        if land:
            git(self.root, "fetch", "-q", str(folder), f"work/{name}:work/{name}")
            git(self.root, "merge", "-q", "--no-ff", "-m", "land", f"work/{name}")
        return folder

    def remove(self, *names):
        return mfg.remove_landed_clones(self.root, list(names), say=self.said.append)

    def test_a_landed_clone_goes_and_its_packet_stays(self):
        folder = self.clone()
        self.assertEqual(self.remove("T"), ["T"])
        self.assertFalse(folder.exists())
        self.assertTrue((self.root / "delegated" / "T" / "packet.toml").exists())

    def test_a_clone_stays_while_a_task_of_its_packet_is_open(self):
        self.task("T", "claimed")
        folder = self.clone()
        self.assertEqual(self.remove("T"), [])
        self.assertTrue(folder.exists())
        self.assertIn("isn't done", self.said[0])

    def test_a_clone_whose_branch_is_not_in_main_stays(self):
        folder = self.clone(land=False)
        self.assertEqual(self.remove("T"), [])
        self.assertTrue(folder.exists())
        self.assertIn("main doesn't contain its branch work/T", self.said[0])

    def test_a_second_branch_not_in_main_keeps_the_clone(self):
        folder = self.clone()
        git(folder, "checkout", "-q", "-b", "work/T-original")
        (folder / "other.txt").write_text("y\n", encoding="utf-8")
        git(folder, "add", "-A")
        git(folder, "commit", "-q", "-m", "other")
        self.assertEqual(self.remove("T"), [])
        self.assertTrue(folder.exists())
        self.assertIn("work/T-original", self.said[0])

    def test_uncommitted_or_untracked_work_keeps_the_clone(self):
        folder = self.clone()
        (folder / "new.txt").write_text("unsaved\n", encoding="utf-8")
        self.assertEqual(self.remove("T"), [])
        self.assertTrue((folder / "new.txt").exists())
        self.assertIn("uncommitted or untracked", self.said[0])

    def test_a_stash_keeps_the_clone(self):
        folder = self.clone()
        (folder / "proof.txt").write_text("changed\n", encoding="utf-8")
        git(folder, "stash", "-q")
        self.assertEqual(self.remove("T"), [])
        self.assertTrue(folder.exists())
        self.assertIn("stash", self.said[0])

    def test_a_clone_a_process_works_in_stays(self):
        folder = self.clone()
        self.busy = [str(folder)]
        self.assertEqual(self.remove("T"), [])
        self.assertTrue(folder.exists())
        self.busy = []
        self.assertEqual(self.remove("T"), [])  # Nor when use can't be told.
        self.assertTrue(folder.exists())

    def test_a_task_with_no_clone_is_ignored(self):
        self.assertEqual(self.remove("T", "NOT-HERE"), [])
        self.assertEqual(self.said, [])


class TidyTests(RemoveLandedTests):
    """`tidy` finds finished work by itself. It reuses the fixture above: a small repository, and
    never the real one."""

    def setUp(self):
        super().setUp()
        self.work = self.base / "work"
        for name, fake in (("work_root", lambda: self.work),
                           ("delegated_workspace", lambda task: self.work / "delegated" / task),
                           ("landing_place_taken", lambda: False),
                           ("queue_folders", lambda: set())):
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)
        patch = mock.patch.object(mfg.workqueue, "queue_dir", lambda: self.work / "queue")
        patch.start()
        self.addCleanup(patch.stop)

    def tidy(self, **kwargs):
        self.said = []
        return mfg.tidy(self.root, say=self.said.append, **kwargs)

    def test_only_a_branch_a_merge_brought_in_counts_as_merged(self):
        self.branch("proof/merged")
        self.branch("proof/open", merge=False)
        git(self.root, "branch", "proof/fresh")  # Made from main, with no work yet.
        folder = self.base / "ff"
        git(self.root, "worktree", "add", "-q", "-b", "proof/ff", str(folder), "main")
        (folder / "ff.txt").write_text("x\n", encoding="utf-8")
        git(folder, "add", "-A")
        git(folder, "commit", "-q", "-m", "ff")
        git(self.root, "merge", "-q", "--ff-only", "proof/ff")  # Now one of main's own commits.
        self.assertEqual(mfg.merged_by_a_merge(self.root), ["proof/merged"])

    def test_it_removes_merged_branches_and_leaves_the_rest(self):
        merged = self.branch("proof/merged")
        unmerged = self.branch("proof/open", merge=False)
        git(self.root, "branch", "proof/fresh")
        self.assertEqual(self.tidy(), 1)
        self.assertFalse(merged.exists())
        self.assertTrue(unmerged.exists())
        self.assertEqual(self.branches(), ["main", "proof/fresh", "proof/open"])

    def test_a_dry_run_says_what_it_would_do_and_does_nothing(self):
        merged = self.branch("proof/merged")
        self.assertEqual(self.tidy(dry_run=True), 1)
        self.assertTrue(merged.exists())
        self.assertIn("proof/merged", self.branches())
        self.assertTrue(any("Would remove the worktree" in line for line in self.said))

    def test_an_idle_build_goes_and_a_used_or_queued_or_recent_one_stays(self):
        import os
        import time
        folders = {name: self.branch(f"proof/{name}", merge=False)
                   for name in ("idle", "recent", "busy", "queued")}
        old = time.time() - 30 * 3600
        for name, folder in folders.items():
            build = folder / ".lake" / "build" / "lib" / "lean"
            build.mkdir(parents=True)
            (build / "X.olean").write_text("compiled", encoding="utf-8")
            if name != "recent":
                for part in (build, build.parent, build.parent.parent):
                    os.utime(part, (old, old))
        (self.root / ".git" / "info" / "exclude").write_text(".lake\n", encoding="utf-8")
        self.busy = ["/somewhere/else", str(folders["busy"])]
        with mock.patch.object(mfg, "queue_folders", lambda: {str(folders["queued"].resolve())}):
            self.assertEqual(self.tidy(), 1)
        self.assertFalse((folders["idle"] / ".lake" / "build").exists())
        self.assertTrue(folders["idle"].exists())  # The worktree and its sources stay.
        for name in ("recent", "busy", "queued"):
            self.assertTrue((folders[name] / ".lake" / "build").exists(), name)
        self.assertEqual(self.tidy(builds=False), 0)

    def test_a_build_only_an_idle_session_holds_goes_after_two_days(self):
        import os
        import time
        folders = {name: self.branch(f"proof/{name}", merge=False)
                   for name in ("session", "recent", "shell", "building", "queued", "nobody")}
        for name, folder in folders.items():
            build = folder / ".lake" / "build" / "lib" / "lean"
            build.mkdir(parents=True)
            (build / "X.olean").write_text("compiled", encoding="utf-8")
            old = time.time() - (10 if name == "recent" else 60) * 3600
            for part in (build, build.parent, build.parent.parent):
                os.utime(part, (old, old))
        (self.root / ".git" / "info" / "exclude").write_text(".lake\n", encoding="utf-8")
        holders = [("claude", str(folders["session"])), ("disclaimer", str(folders["session"] / "tests")),
                   ("claude", str(folders["recent"])),
                   ("claude", str(folders["shell"])), ("bash", str(folders["shell"])),
                   ("claude", str(folders["building"])), ("lake", str(folders["building"])),
                   ("claude", str(folders["queued"])), ("Python", "/somewhere/else")]
        with mock.patch.object(mfg, "queue_folders", lambda: {str(folders["queued"].resolve())}):
            found = mfg.session_held_builds(self.root, 48.0, holders=holders)
            self.assertEqual(found, [folders["session"]])
            self.assertEqual(mfg.session_held_builds(self.root, 48.0, holders=[]), [])
            # In a tidy: every folder with a process is in use, so only this rule frees one.
            self.busy = [place for _, place in holders]
            with mock.patch.object(mfg, "folder_holders", lambda: holders):
                self.assertEqual(self.tidy(dry_run=True), 2)   # `nobody` by the old rule, too.
                self.assertTrue((folders["session"] / ".lake" / "build").exists())
                self.assertEqual(self.tidy(), 2)
        self.assertFalse((folders["session"] / ".lake" / "build").exists())
        self.assertTrue(folders["session"].exists())
        self.assertTrue(any("only an idle session sits" in line for line in self.said))
        for name in ("recent", "shell", "building", "queued"):
            self.assertTrue((folders[name] / ".lake" / "build").exists(), name)

    def test_the_holders_of_folders_are_read_from_lsof(self):
        listing = "p1\ncclaude\nfcwd\nn/a/b\np2\nclake\nfcwd\nn/c d/e\np3\nfcwd\nn/f\n"
        done = mock.Mock(stdout=listing)
        with mock.patch.object(mfg.subprocess, "run", lambda *a, **k: done):
            self.assertEqual(mfg.folder_holders(), [("claude", "/a/b"), ("lake", "/c d/e"), ("", "/f")])

        def broken(*a, **k):
            raise OSError("no lsof")
        with mock.patch.object(mfg.subprocess, "run", broken):
            self.assertEqual(mfg.folder_holders(), [])

    def test_a_stopped_landings_trial_merge_goes_unless_a_landing_runs(self):
        trial = self.work / "trial-merge" / "land-x"
        trial.mkdir(parents=True)
        with mock.patch.object(mfg, "landing_place_taken", lambda: True):
            self.assertEqual(self.tidy(), 0)
        self.assertTrue(trial.exists())
        self.assertEqual(self.tidy(), 1)
        self.assertFalse(trial.exists())

    def test_old_logs_go_and_new_ones_stay(self):
        import os
        import time
        logs = self.work / "queue" / "logs"
        logs.mkdir(parents=True)
        for name, days in (("old.log", 20), ("new.log", 1)):
            (logs / name).write_text("x", encoding="utf-8")
            when = time.time() - days * 86400
            os.utime(logs / name, (when, when))
        self.assertEqual(self.tidy(), 1)
        self.assertEqual(sorted(p.name for p in logs.iterdir()), ["new.log"])

    def test_nothing_is_tidied_when_use_cannot_be_told_or_off_main(self):
        merged = self.branch("proof/merged")
        self.busy = []
        self.assertEqual(self.tidy(), 0)
        self.busy = ["/somewhere/else"]
        git(self.root, "switch", "-q", "-c", "elsewhere")
        self.assertEqual(self.tidy(), 0)
        self.assertTrue(merged.exists())

    def test_the_automatic_tidy_never_runs_under_a_tests_lock(self):
        import os
        called = []
        with mock.patch.object(mfg, "tidy", lambda *a, **k: called.append(a)), \
                mock.patch.dict(os.environ, {mfg.buildlock.PATH_VARIABLE: "/tmp/x.lock"}):
            mfg.tidy_after(self.root, builds=True)
        self.assertEqual(called, [])


if __name__ == "__main__":
    unittest.main()
