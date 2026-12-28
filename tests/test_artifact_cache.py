"""Lake's artifact cache is used only where it is safe, and `tidy` prunes only what Lake can
put back."""
import os
import shutil
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import buildlock  # noqa: E402
import mfg  # noqa: E402

DAY = 86400.0


class ArtifactCacheEnvTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        self.folder = self.base / "lake-cache" / "v1-abc"
        (self.folder / "cache").mkdir(parents=True)
        for patch in (mock.patch.object(mfg, "artifact_cache_dir", lambda root: self.folder),
                      mock.patch.dict(os.environ)):
            patch.start()
            self.addCleanup(patch.stop)
        os.environ.pop(buildlock.PATH_VARIABLE, None)
        os.environ.pop(mfg.CACHE_SWITCH, None)

    def test_off_until_populated(self):
        self.assertEqual(mfg.artifact_cache_env(self.base), {})

    def test_on_once_populated(self):
        (self.folder / "READY").write_text("now\n", encoding="utf-8")
        env = mfg.artifact_cache_env(self.base)
        self.assertEqual(env["LAKE_CACHE_DIR"], str(self.folder / "cache"))
        self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "true")
        self.assertEqual(env["LAKE_RESTORE_ARTIFACTS"], "true")

    def test_switch_and_test_lock_turn_it_off(self):
        (self.folder / "READY").write_text("now\n", encoding="utf-8")
        with mock.patch.dict(os.environ, {mfg.CACHE_SWITCH: "0"}):
            self.assertEqual(mfg.artifact_cache_env(self.base), {})
        with mock.patch.dict(os.environ, {buildlock.PATH_VARIABLE: "x"}):
            self.assertEqual(mfg.artifact_cache_env(self.base), {})

    def test_off_where_the_cache_cannot_be_written(self):
        (self.folder / "READY").write_text("now\n", encoding="utf-8")
        os.chmod(self.folder / "cache", 0o500)
        self.addCleanup(os.chmod, self.folder / "cache", 0o700)
        self.assertEqual(mfg.artifact_cache_env(self.base), {})

    def test_another_checkouts_variables_are_dropped(self):
        env = {"LAKE_CACHE_DIR": "/elsewhere", "LAKE_ARTIFACT_CACHE": "true", "KEEP": "1"}
        self.assertEqual(mfg.with_artifact_cache(env, self.base), {"KEEP": "1"})


class PruneTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.base, True)
        self.caches, self.stores = self.base / "lake-cache", self.base / "stores"
        self.now = time.time()
        self.said = []

    def cache(self, key, store=True):
        folder = self.caches / key
        (folder / "cache" / "artifacts").mkdir(parents=True)
        (folder / "READY").write_text("then\n", encoding="utf-8")
        os.utime(folder / "READY", (self.now - 40 * DAY,) * 2)
        if store:
            (self.stores / key).mkdir(parents=True)
        return folder

    def artifact(self, folder, name, days):
        path = folder / "cache" / "artifacts" / name
        path.write_text(name, encoding="utf-8")
        os.utime(path, (self.now - days * DAY,) * 2)
        return path

    def prune(self, dry_run=False):
        return mfg.prune_artifact_caches(self.base, dry_run, self.said.append, self.now,
                                         self.caches, self.stores)

    def test_only_old_unlinked_library_files_go(self):
        folder = self.cache("v1-abc")
        old = self.artifact(folder, "old.olean", 20)
        new = self.artifact(folder, "new.olean", 2)
        dependency = self.artifact(folder, "dep.olean", 50)  # From before READY.
        linked = self.artifact(folder, "linked.olean", 20)
        os.link(linked, self.base / "in-a-build-folder.olean")
        self.assertEqual(self.prune(), 1)
        self.assertFalse(old.exists())
        for kept in (new, dependency, linked):
            self.assertTrue(kept.exists(), kept.name)

    def test_dry_run_deletes_nothing(self):
        folder = self.cache("v1-abc")
        old = self.artifact(folder, "old.olean", 20)
        gone = self.cache("v0-old", store=False)
        self.assertEqual(self.prune(dry_run=True), 2)
        self.assertTrue(old.exists() and gone.is_dir())

    def test_cache_of_a_store_that_is_gone(self):
        gone = self.cache("v0-old", store=False)
        self.assertEqual(self.prune(), 1)
        self.assertFalse(gone.exists())

    def test_unpopulated_cache_is_left(self):
        folder = self.cache("v1-abc")
        (folder / "READY").unlink()
        old = self.artifact(folder, "old.olean", 20)
        self.assertEqual(self.prune(), 0)
        self.assertTrue(old.exists())


if __name__ == "__main__":
    unittest.main()
