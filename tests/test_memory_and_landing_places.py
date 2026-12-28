"""The machine's landing place, and the memory place that is no more. Standard library only;
builds nothing."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))


class PlacesTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.env = dict(os.environ, MFG_BUILD_LOCK=str(Path(self.tmp.name) / "build.lock"))

    def run_python(self, code: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-c", code], cwd=ROOT, env=self.env,
                              capture_output=True, text=True, timeout=60)

    def test_one_landing_place(self):
        code = (
            "import sys; sys.path.insert(0, 'tools'); import mfg\n"
            "a = mfg.landing_only_one(); assert a is not None\n"
            "assert mfg.landing_place_taken()\n"
            "assert mfg.landing_only_one() is None\n"
            "with a: pass\n"
            "assert not mfg.landing_place_taken()\n"
            "print('ok')\n")
        result = self.run_python(code)
        self.assertEqual(result.stdout.strip(), "ok", result.stderr)

    def test_readers_of_the_export_no_longer_wait_for_each_other(self):
        """The memory place is gone (4 December 2026): the export loads in 115 MB, so nothing
        takes a lock to read it, and no lock file is made."""
        result = self.run_python("import sys; sys.path.insert(0, 'tools'); import mfg\n"
                                 "print(hasattr(mfg, 'memory_place'))\n")
        self.assertEqual(result.stdout.strip(), "False", result.stderr)
        self.assertFalse((Path(self.tmp.name) / "memory.lock").exists())


if __name__ == "__main__":
    unittest.main()
