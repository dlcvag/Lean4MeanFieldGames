"""Small housekeeping: old declaration indexes, the oldest worktrees, and a holder's empty record."""
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import buildlock  # noqa: E402
import mfg  # noqa: E402


class Case(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()


class DeclIndexTests(Case):
    def setUp(self):
        super().setUp()
        self.folder, self.stores = self.base / "decl-index", self.base / "stores"
        (self.stores / "v1-aaa").mkdir(parents=True)
        self.folder.mkdir()
        self.now = time.time()
        self.said = []

    def index(self, name, days_old=0.0):
        path = self.folder / name
        path.write_text("x", encoding="utf-8")
        os.utime(path, (self.now - days_old * 86400,) * 2)
        return path

    def prune(self, dry_run=False):
        return mfg.prune_decl_indexes(dry_run, self.said.append, self.now, self.folder, self.stores)

    def test_a_stores_index_goes_with_its_store_and_stays_while_the_store_is_there(self):
        kept, gone = self.index("v1-aaa.sqlite", 90), self.index("v0-old.sqlite", 1)
        side = self.index("v0-old.sqlite-wal", 1)
        self.assertEqual(self.prune(), 1)
        self.assertTrue(kept.exists())
        self.assertFalse(gone.exists() or side.exists())
        self.assertIn("whose store is gone", self.said[0])

    def test_a_checkouts_index_goes_once_nothing_has_written_it_for_two_weeks(self):
        new = self.index("checkout-aaa.sqlite", mfg.INDEX_KEEP_DAYS - 1)
        old = self.index("checkout-bbb.sqlite", mfg.INDEX_KEEP_DAYS + 1)
        self.assertEqual(self.prune(), 1)
        self.assertTrue(new.exists())
        self.assertFalse(old.exists())

    def test_a_dry_run_deletes_nothing_and_a_missing_folder_is_no_error(self):
        old = self.index("checkout-bbb.sqlite", 60)
        self.assertEqual(self.prune(dry_run=True), 1)
        self.assertTrue(old.exists())
        self.assertIn("Would delete", self.said[0])
        self.assertEqual(mfg.prune_decl_indexes(False, self.said.append, self.now,
                                                self.base / "none", self.stores), 0)


class OldestWorktreeTests(Case):
    def git(self, *args, when=None):
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@localhost",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@localhost")
        if when:
            env["GIT_AUTHOR_DATE"] = env["GIT_COMMITTER_DATE"] = f"{int(when)} +0000"
        subprocess.run(["git", *args], cwd=self.base, env=env, check=True, capture_output=True)

    def test_the_warning_names_the_branches_committed_to_longest_ago(self):
        now = time.time()
        self.git("init", "-q", "-b", "main")
        self.git("commit", "-q", "--allow-empty", "-m", "start", when=now)
        for name, days in (("fresh", 0), ("older", 5), ("oldest", 9), ("middle", 2)):
            self.git("switch", "-q", "-c", name, "main")
            self.git("commit", "-q", "--allow-empty", "-m", name, when=now - days * 86400 - 60)
        branches = ["fresh", "older", "oldest", "middle"]
        self.assertEqual(mfg.oldest_worktrees(self.base, branches),
                         "oldest (9 days), older (5 days), middle (2 days)")
        said = mfg.worktree_warning(self.base, branches)
        self.assertIn("4 worktrees hold work that isn't on main", said)
        self.assertIn("Last committed to longest ago: oldest (9 days)", said)

    def test_a_branch_that_is_gone_is_left_out(self):
        self.git("init", "-q", "-b", "main")
        self.git("commit", "-q", "--allow-empty", "-m", "start")
        self.assertEqual(mfg.oldest_worktrees(self.base, ["none"]), "")
        self.assertNotIn("longest ago", mfg.worktree_warning(self.base, ["none"]))


class EmptyRecordTests(Case):
    def test_an_empty_record_is_read_again_before_it_is_reported(self):
        lock = self.base / "build.lock"
        readings = iter([{}, {}, {"pid": 7}])
        with mock.patch.dict(os.environ, {buildlock.PATH_VARIABLE: str(lock)}), \
                mock.patch.object(buildlock, "_locked", return_value=True), \
                mock.patch.object(buildlock, "_read", lambda fd: next(readings)), \
                mock.patch.object(buildlock, "EMPTY_RECORD_PAUSE", 0.0):
            self.assertEqual(buildlock.holders(), [{"pid": 7}])

    def test_a_record_that_stays_empty_is_still_a_holder(self):
        lock = self.base / "build.lock"
        with mock.patch.dict(os.environ, {buildlock.PATH_VARIABLE: str(lock)}), \
                mock.patch.object(buildlock, "_locked", return_value=True), \
                mock.patch.object(buildlock, "_read", lambda fd: {}), \
                mock.patch.object(buildlock, "EMPTY_RECORD_PAUSE", 0.0):
            self.assertEqual(buildlock.holders(), [{}])


if __name__ == "__main__":
    unittest.main()
