"""`mfg.py elaborate` runs `lean` on one file with the options the build gives it."""
import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import mfg  # noqa: E402

LAKEFILE = """name = "P"

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[lean_lib]]
name = "A"
"""


class ElaborateTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.package = self.base / "package"
        (self.package / "lean" / "A").mkdir(parents=True)
        (self.package / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
        self.file = self.package / "lean" / "A" / "B.lean"
        self.file.write_text("theorem t : True := trivial\n", encoding="utf-8")
        self.calls = []

    def run_in(self, code=0):
        def runner(command, purpose, timeout, light=False):
            self.calls.append((command, os.getcwd(), light))
            return code
        return runner

    def elaborate(self, *files, code=0, **options):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = mfg.elaborate([str(f) for f in files], run_in=self.run_in(code), **options)
        return status, out.getvalue()

    def test_the_options_are_those_of_the_lakefile_with_dotted_names_whole(self):
        self.assertEqual(mfg.lean_options(self.package),
                         ["-Dpp.unicode.fun=true", "-DautoImplicit=false",
                          "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"])

    def test_a_package_with_no_options_gives_none(self):
        (self.package / "lakefile.toml").write_text('name = "P"\n', encoding="utf-8")
        self.assertEqual(mfg.lean_options(self.package), [])

    def test_a_file_is_elaborated_in_its_package_with_the_options_in_a_light_place(self):
        status, said = self.elaborate(self.file)
        self.assertEqual(status, 0)
        (command, cwd, light), = self.calls
        self.assertEqual(command[:4], ["--", "lake", "env", "lean"])
        self.assertIn("-DmaxSynthPendingDepth=3", command)
        self.assertEqual(command[-1], str(self.file))
        self.assertEqual(Path(cwd).resolve(), self.package)
        self.assertTrue(light)
        self.assertIn("elaborates", said)

    def test_the_folder_is_as_it_was_afterwards_and_a_failure_is_the_status(self):
        before = os.getcwd()
        status, said = self.elaborate(self.file, code=1)
        self.assertEqual((status, os.getcwd()), (1, before))
        self.assertIn("failed", said)

    def test_a_copy_outside_a_package_needs_the_package_named(self):
        copy = self.base / "copy.lean"
        copy.write_text("theorem t : True := trivial\n", encoding="utf-8")
        status, said = self.elaborate(copy)
        self.assertEqual((status, self.calls), (2, []))
        self.assertIn("--package", said)
        status, _ = self.elaborate(copy, package=self.package)
        self.assertEqual(status, 0)
        self.assertEqual(Path(self.calls[0][1]).resolve(), self.package)

    def test_a_missing_file_and_a_folder_that_is_no_package_are_refused(self):
        self.assertEqual(self.elaborate(self.base / "none.lean")[0], 2)
        self.assertEqual(self.elaborate(self.file, package=self.base)[0], 2)
        self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
