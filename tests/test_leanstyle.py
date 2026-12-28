"""Tests of the text checks of Lean files, which run before anything is compiled."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import leanstyle  # noqa: E402
from test_preflight import CONFIG, Fixture, THEOREM  # noqa: E402

HEADER = """/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Tails
-/

namespace AnalysisBase.Lp

"""
GOOD = HEADER + """/-- All tails vanish. -/
theorem tails (n : ℕ) : n = n := by
  rfl

end AnalysisBase.Lp
"""
MODULE = ["AnalysisBase", "Lp", "T.lean"]


def rules(text, module=MODULE, names=()):
    return [(f.rule, f.refuse) for f in leanstyle.findings(module, text, set(names))]


class OneFile(unittest.TestCase):
    def test_a_file_that_follows_the_conventions_has_no_findings(self):
        self.assertEqual(rules(GOOD, names=[THEOREM]), [])

    def test_a_missing_header_is_refused(self):
        self.assertIn(("header", True), rules(GOOD.replace("Copyright (c) 2026", "(c) 2026")))

    def test_an_adapted_file_keeps_two_copyright_lines(self):
        adapted = GOOD.replace(
            "Copyright (c) 2026 Diogo Gomes. All rights reserved.\n",
            "Copyright (c) 2026 Scott Armstrong and Julia Kempe. All rights reserved.\n"
            "Modifications copyright (c) 2026 Diogo Gomes.\n")
        self.assertEqual(rules(adapted), [])

    def test_a_missing_module_docstring_is_refused(self):
        self.assertIn(("module-doc", True), rules(GOOD.replace("/-!\n# Tails\n-/\n", "")))

    def test_a_long_line_is_refused_and_counted_in_characters(self):
        long = GOOD.replace("  rfl", "  rfl -- " + "x" * 100)
        self.assertIn(("long-line", True), rules(long))
        exact = GOOD.replace("  rfl", "  " + "ℝ" * 98)  # 100 characters, more bytes
        self.assertNotIn(("long-line", True), rules(exact))

    def test_a_long_line_with_a_link_is_allowed(self):
        self.assertEqual(rules(GOOD.replace("  rfl", "  rfl -- https://example.org/" + "x" * 100)),
                         [])

    def test_file_length_warns_and_then_refuses(self):
        self.assertIn(("long", False), rules(GOOD + "-- x\n" * 1000))
        self.assertIn(("too-long", True), rules(GOOD + "-- x\n" * 1500))

    def test_a_raised_heartbeat_limit_is_a_warning(self):
        text = GOOD.replace("/-- All", "set_option maxHeartbeats 400000 in\n/-- All")
        self.assertEqual(rules(text), [("heartbeats", False)])

    def test_a_heartbeat_limit_in_a_comment_is_not_one(self):
        self.assertEqual(rules(GOOD.replace("  rfl", "  rfl -- set_option maxHeartbeats 9")), [])

    def test_a_file_level_universe_is_a_warning(self):
        self.assertEqual(rules(GOOD.replace("namespace", "universe u\n\nnamespace", 1)),
                         [("universe", False)])

    def test_the_namespace_is_the_chapter_or_inside_it(self):
        self.assertEqual(rules(GOOD.replace("AnalysisBase.Lp", "AnalysisBase.Lp.Tails")), [])
        self.assertEqual(rules(GOOD.replace("AnalysisBase.Lp", "AnalysisBase")), [])
        self.assertEqual(rules(GOOD.replace("AnalysisBase.Lp", "PDEBase.Lp")),
                         [("namespace", False)])
        self.assertEqual(rules(GOOD.replace("namespace AnalysisBase.Lp", "section")),
                         [("namespace", False)])

    def test_spec_and_challenge_folders_are_not_part_of_the_namespace(self):
        self.assertEqual(rules(GOOD, ["AnalysisBase", "Spec", "Lp", "T.lean"]), [])
        self.assertEqual(rules(GOOD, ["Challenges", "AnalysisBase", "Lp", "T.lean"]), [])

    def test_a_library_root_module_needs_no_namespace(self):
        root = GOOD.replace("namespace AnalysisBase.Lp\n", "").replace("end AnalysisBase.Lp\n", "")
        self.assertEqual(rules(root, ["AnalysisBase.lean"]), [])

    def test_a_definition_without_a_docstring_is_a_warning(self):
        text = GOOD.replace("end AnalysisBase.Lp", "def two : ℕ := 2\n\nend AnalysisBase.Lp")
        found = leanstyle.findings(MODULE, text, set())
        self.assertEqual([(f.rule, f.key, f.line) for f in found],
                         [("docstring", "AnalysisBase.Lp.two", 18)])

    def test_attributes_and_modifiers_sit_between_a_docstring_and_its_declaration(self):
        text = GOOD.replace("theorem tails", "@[simp]\nprotected theorem tails")
        self.assertEqual(rules(text, names=["AnalysisBase.Lp.tails"]), [])

    def test_a_private_definition_needs_no_docstring(self):
        text = GOOD.replace("end AnalysisBase.Lp", "private def two : ℕ := 2\n\nend AnalysisBase.Lp")
        self.assertEqual(rules(text), [])

    def test_only_a_theorem_that_a_note_names_needs_a_docstring(self):
        bare = GOOD.replace("/-- All tails vanish. -/\n", "")
        self.assertEqual(rules(bare), [])
        self.assertEqual(rules(bare, names=[THEOREM]), [("docstring", False)])

    def test_an_ordinary_comment_is_not_a_docstring(self):
        text = GOOD.replace("/-- All tails vanish. -/", "/- All tails vanish. -/")
        self.assertEqual(rules(text, names=[THEOREM]), [("docstring", False)])

    def test_a_declaration_inside_a_comment_or_a_string_is_not_one(self):
        text = GOOD.replace("  rfl", '  rfl\n\n/- old:\ndef gone : ℕ := 1\n-/\n'
                                      '/-- A string. -/\ndef s : String := "\ndef inner := 1\n"')
        self.assertEqual(rules(text), [])

    def test_nested_comments_end_where_they_should(self):
        text = "/- a /- b -/ c -/ x /-- d -/"
        self.assertEqual(leanstyle.comments(text), [(0, 17, False), (20, 28, True)])


class OnABranch(Fixture):
    def lean(self, text, rel="lean/AnalysisBase/Lp/T.lean"):
        self.write(rel, text)

    def commit_on_main(self, rel, text):
        self.git("switch", "-q", "main")
        self.write(rel, text)
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "x")
        self.git("switch", "-q", "work/X")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "merge", "-q", "main")

    def report(self, **kwargs):
        import preflight
        return preflight.report(self.root, **kwargs)

    def test_a_good_new_file_passes(self):
        self.lean(GOOD)
        self.assertEqual(self.report(), ([], []))

    def test_a_new_file_with_a_long_line_is_refused(self):
        self.lean(GOOD.replace("  rfl", "  rfl -- " + "x" * 100))
        problems, _ = self.report()
        self.assertEqual(len(problems), 1)
        self.assertIn("lean/AnalysisBase/Lp/T.lean:16: the line has 109 columns", problems[0])

    def test_what_the_file_already_had_is_not_the_branchs(self):
        old = GOOD.replace("  rfl", "  rfl -- " + "x" * 100).replace("/-!\n# Tails\n-/\n", "")
        self.commit_on_main("lean/AnalysisBase/Lp/T.lean", old)
        self.lean(old + "\n-- a harmless addition\n")
        self.assertEqual(self.report(), ([], []))

    def test_a_new_fault_in_an_old_file_is_reported(self):
        old = GOOD.replace("  rfl", "  rfl -- " + "x" * 100)
        self.commit_on_main("lean/AnalysisBase/Lp/T.lean", old)
        self.lean(old + "-- " + "y" * 100 + "\n")
        problems, _ = self.report()
        self.assertEqual(len(problems), 1)
        self.assertIn("yyy", (self.root / "lean/AnalysisBase/Lp/T.lean").read_text().split("\n")[
            int(problems[0].split(":")[1]) - 1])

    def test_files_outside_the_source_folders_are_left_alone(self):
        self.lean("no header", rel="tools/lean/Check.lean")
        self.lean("no header", rel="vendor/X/Y.lean")
        self.assertEqual(self.report(), ([], []))

    def test_a_papers_package_is_checked_like_the_library(self):
        self.lean("no header\n", rel="examples/P2020/lean/Papers/P2020/Main.lean")
        problems, _ = self.report()
        self.assertTrue(any("copyright header" in p for p in problems), problems)

    def test_a_solution_that_restates_its_challenge_differently_gets_a_warning(self):
        self.add_note(__import__("test_preflight").note())
        self.add_config(lean=False)
        self.lean(GOOD.replace("theorem tails", "theorem tails {α : Type*}"),
                  rel="Challenges/AnalysisBase/Lp/T.lean")
        self.lean(GOOD)
        problems, warnings = self.report()
        self.assertEqual(problems, [])
        self.assertEqual(len(warnings), 1)
        self.assertIn("`tails` isn't written as in its challenge", warnings[0])

    def test_a_solution_that_copies_its_challenge_gets_none(self):
        self.add_note(__import__("test_preflight").note())
        self.add_config(lean=False)
        self.lean(GOOD.replace("by\n  rfl", "by\n  sorry"), rel="Challenges/AnalysisBase/Lp/T.lean")
        self.lean(GOOD.replace("(n : ℕ) :", "(n : ℕ)\n    :"))
        self.assertEqual(self.report(), ([], []))

    def test_listing_everything_gives_warnings_only(self):
        self.lean("no header\n")
        problems, warnings = self.report(everything=True)
        self.assertEqual(problems, [])
        self.assertTrue(any("copyright header" in w for w in warnings), warnings)


if __name__ == "__main__":
    unittest.main()
