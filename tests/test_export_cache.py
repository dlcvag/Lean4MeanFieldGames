"""The export is loaded once per version of its files, so one command holds one copy of it."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import mfg  # noqa: E402


def write_export(directory: Path, marker: str) -> None:
    for name in ("production", "challenges"):
        (directory / f"{name}.json").write_text(
            json.dumps({"requested": {marker: {"module": "M"}}, "project": []}), encoding="utf-8")
    (directory / "checks.json").write_text(json.dumps({"marker": marker}), encoding="utf-8")


class ExportCacheTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        mfg._LOADED.clear()
        self.addCleanup(mfg._LOADED.clear)
        self.addCleanup(self.tmp.cleanup)

    def test_a_second_load_returns_the_same_objects(self):
        write_export(self.dir, "a")
        with mock.patch.object(mfg, "read_export", wraps=mfg.read_export) as reader:
            first = mfg.read_exports(self.dir)
            second = mfg.read_exports(self.dir)
        self.assertIs(first[0], second[0])
        self.assertIs(first[2], second[2])
        self.assertEqual(reader.call_count, 2)  # production and challenges, once each

    def test_a_changed_export_is_read_again_and_the_old_one_dropped(self):
        write_export(self.dir, "a")
        first = mfg.read_exports(self.dir)
        write_export(self.dir, "bb")
        later = os.stat(self.dir / "checks.json").st_mtime_ns + 10**9
        for name in mfg.EXPORT_FILES:
            os.utime(self.dir / name, ns=(later, later))
        second = mfg.read_exports(self.dir)
        self.assertIsNot(first[0], second[0])
        self.assertEqual(second[2], {"marker": "bb"})
        self.assertEqual(len(mfg._LOADED), 1)

    def test_load_state_uses_the_cache(self):
        write_export(self.dir, "a")
        with mock.patch.object(mfg, "ensure_current"), \
                mock.patch.object(mfg, "state_dir", return_value=self.dir):
            first = mfg.load_state(Path("."))
            second = mfg.load_state(Path("."))
        self.assertIs(first[1], second[1])


if __name__ == "__main__":
    unittest.main()


class ExportPhaseTests(unittest.TestCase):
    """A landing's account says where the build and export before the gates spend their time."""

    def test_compute_times_its_pieces(self):
        with mock.patch.object(mfg, "ensure_current", lambda root: None), \
                mock.patch.object(mfg, "read_exports", lambda folder: ({"requested": {}}, {"requested": {}}, {})), \
                mock.patch.object(mfg.coherence, "build", lambda *a: ({}, [], {}, {})), \
                mock.patch.object(mfg.PhaseTimer, "finish", lambda self: None), \
                mfg.phase_timing("a test") as phases:
            mfg.compute(Path("."))
        self.assertEqual([name for name, _ in phases.rows],
                         ["compute: rebuild if stale", "compute: read the export", "compute: coherence"])

    def test_an_export_times_each_piece_of_its_work(self):
        done = {}
        with mock.patch.object(mfg, "start_export", lambda root: None), \
                mock.patch.object(mfg, "export_work", lambda root: {"export:checks": lambda: 1,
                                                                    "export:production": lambda: 2}), \
                mock.patch.object(mfg, "finish_export", lambda root, results, digest: done.update(results)), \
                mock.patch.object(mfg.PhaseTimer, "finish", lambda self: None), \
                mfg.phase_timing("a test") as phases:
            mfg.export(Path("."), "digest")
        self.assertEqual(done, {"export:checks": 1, "export:production": 2})
        self.assertEqual(sorted(name for name, _ in phases.rows),
                         ["export export:checks", "export export:production"])
