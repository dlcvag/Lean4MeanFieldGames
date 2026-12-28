"""`mfg.py audit-form` tells an auditor, before its run ends, what recording its audit would refuse."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import mfg  # noqa: E402

TABLE = ("| Binder or hypothesis | Classification |\n|---|---|\n"
         "| `x : ℝ` | source |\n| `hx : 0 < x` | {second} |\n")


class AuditFormTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def write(self, name, text):
        path = Path(self.tmp.name) / name
        path.write_text(text, encoding="utf-8")
        return path

    def check(self, *paths):
        self.said = []
        return mfg.audit_form(list(paths), say=self.said.append)

    def test_a_well_formed_passing_comparison_passes(self):
        path = self.write("a.md", "Verdict: PASS\n\n" + TABLE.format(second="standing"))
        self.assertEqual(self.check(path), 0)
        self.assertIn("the form is right (PASS)", self.said[0])

    def test_a_ruled_row_without_its_place_is_reported(self):
        path = self.write("a.md", "Verdict: PASS\n\n" + TABLE.format(second="ruled"))
        self.assertEqual(self.check(path), 1)
        self.assertIn("doesn't say where the ruling is", self.said[0])

    def test_a_ruled_row_with_its_place_passes(self):
        text = "Verdict: PASS\n\n" + TABLE.format(second="ruled (docs/SPEC_CHANGES.md, 2 December)")
        self.assertEqual(self.check(self.write("a.md", text)), 0)

    def test_an_excess_row_fails_a_passing_audit_and_not_a_failing_one(self):
        table = TABLE.format(second="excess")
        self.assertEqual(self.check(self.write("a.md", "Verdict: PASS\n\n" + table)), 1)
        self.assertIn("is excess", self.said[0])
        self.assertEqual(self.check(self.write("b.md", "Verdict: FAIL\n\n" + table)), 0)

    def test_no_table_no_verdict_two_verdicts_and_an_empty_file_are_reported(self):
        self.assertEqual(self.check(self.write("a.md", "Verdict: PASS\n\nNo table here.\n")), 1)
        self.assertIn("no table of binders", self.said[0])
        table = TABLE.format(second="source")
        self.assertEqual(self.check(self.write("b.md", table)), 1)
        self.assertIn("Verdict: PASS", self.said[0])
        self.assertEqual(self.check(self.write("c.md", "Verdict: PASS\nVerdict: FAIL\n" + table)), 1)
        self.assertEqual(self.check(self.write("d.md", "\n")), 1)
        self.assertIn("it is empty", self.said[0])

    def test_one_bad_file_among_several_fails_and_each_is_named(self):
        good = self.write("good.md", "Verdict: PASS\n\n" + TABLE.format(second="typing"))
        bad = self.write("bad.md", "Verdict: PASS\n")
        missing = Path(self.tmp.name) / "missing.md"
        self.assertEqual(self.check(good, bad, missing), 1)
        self.assertEqual(len(self.said), 3)
        self.assertIn("can't be read", self.said[2])

    def test_the_command_runs_anywhere_and_writes_nothing(self):
        path = self.write("a.md", "Verdict: PASS\n\n" + TABLE.format(second="ruled"))
        before = sorted(p.name for p in Path(self.tmp.name).iterdir())
        done = subprocess.run([sys.executable, str(TOOLS / "mfg.py"), "audit-form", str(path)],
                              cwd=self.tmp.name, capture_output=True, text=True)
        self.assertEqual(done.returncode, 1)
        self.assertIn("would be refused", done.stdout)
        self.assertEqual(sorted(p.name for p in Path(self.tmp.name).iterdir()), before)

    def test_both_audit_prompts_tell_the_auditor_to_run_it_by_the_full_path_of_these_tools(self):
        self.assertIn("audit-form", mfg.AUDIT_FORM)
        self.assertNotIn("`python3 tools/mfg.py audit-form", mfg.AUDIT_FORM)
        import shlex
        self.assertIn(f"python3 {shlex.quote(str(TOOLS / 'mfg.py'))} audit-form", mfg.AUDIT_FORM)

    def test_it_works_from_another_checkouts_folder_on_a_path_relative_to_it(self):
        other = Path(self.tmp.name) / "branch"
        (other / "reviews").mkdir(parents=True)
        (other / "reviews" / "N.comparison.md").write_text(
            "Verdict: PASS\n\n" + TABLE.format(second="typing"), encoding="utf-8")
        done = subprocess.run([sys.executable, str(TOOLS / "mfg.py"), "audit-form",
                               "reviews/N.comparison.md"], cwd=other, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("the form is right", done.stdout)

    def test_it_agrees_with_what_recording_checks(self):
        for second in ("source", "ruled", "excess", "nonsense"):
            text = "Verdict: PASS\n\n" + TABLE.format(second=second)
            self.assertEqual(mfg.comparison_form_problems(text), mfg.comparison_table_problems(text))


    def test_a_home_folder_is_reported(self):
        text = ("Verdict: PASS\n\nRan /Users/alice/Work/repo/tools/mfg.py audit-form.\n\n"
                + TABLE.format(second="source"))
        path = self.write("a.md", text)
        self.assertEqual(self.check(path), 1)
        self.assertIn("names a home folder (line 3)", self.said[0])
        self.assertIn("home folder", mfg.comparison_form_problems(text)[0])

    def test_relative_paths_and_placeholders_pass(self):
        text = ("Verdict: PASS\n\nSee lean/PDEBase/X.lean:12, ~/WorkLocal/x and /Users/you/repo.\n\n"
                + TABLE.format(second="source"))
        self.assertEqual(self.check(self.write("a.md", text)), 0)

    def test_the_prompt_asks_for_relative_paths(self):
        self.assertIn("No absolute paths", mfg.AUDIT_FORM)

    def test_a_comparison_rewritten_for_release_is_not_drift(self):
        import hashlib
        import json
        root = Path(self.tmp.name)
        (root / "reviews").mkdir()
        # In two parts, so that a clean-up of home paths in tracked files leaves it alone.
        old, new = b"Ran /Users/" + b"gomesd/x\n", b"Ran ~/x\n"
        self.assertNotEqual(old, new)
        (root / "reviews" / "N.comparison.md").write_bytes(new)
        h = lambda b: hashlib.sha256(b).hexdigest()
        self.assertFalse(mfg.rewritten_for_release(root, "reviews/N.comparison.md", h(old), h(new)))
        (root / "reviews" / "REWRITTEN_PATHS.json").write_text(json.dumps(
            {"reviews/N.comparison.md": {"original_sha256": h(old), "published_sha256": h(new)}}))
        self.assertTrue(mfg.rewritten_for_release(root, "reviews/N.comparison.md", h(old), h(new)))
        self.assertFalse(mfg.rewritten_for_release(root, "reviews/N.comparison.md", h(old), h(b"x")))

if __name__ == "__main__":
    unittest.main()
