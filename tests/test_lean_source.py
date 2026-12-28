"""Tests of the source scans: masking comments and strings, the metaprogramming lint, header
imports and import roots. They read text only, so they need no Lean."""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import mfg  # noqa: E402
import project  # noqa: E402


def lint(text: str) -> list[str]:
    return mfg.metaprogramming_problems(Path("A.lean"), project.mask_lean(text))


class MaskTests(unittest.TestCase):
    def test_nested_comments_are_masked_whole(self):
        code = project.mask_lean("/- a /- b -/ run_cmd -/ theorem x : True := trivial\n")
        self.assertNotIn("run_cmd", code)
        self.assertIn("theorem x", code)

    def test_a_comment_marker_in_a_string_doesnt_hide_code(self):
        code = project.mask_lean('def s := "/-"\nrun_cmd foo\ndef t := "-/"\n')
        self.assertIn("run_cmd", code)
        self.assertNotIn("/-", code)

    def test_a_quote_in_a_character_literal_doesnt_start_a_string(self):
        self.assertIn("run_cmd", project.mask_lean("def c := '\"'\nrun_cmd foo\n"))

    def test_primes_in_names_and_notation_are_not_characters(self):
        code = project.mask_lean("theorem y : ∑' n, f' n = g' := rfl\n")
        self.assertIn("f' n = g'", code)

    def test_raw_strings_and_escapes_are_masked(self):
        code = project.mask_lean('def s := r#"run_cmd "x"# \ndef t := "a\\"run_cmd"\nelab\n')
        self.assertEqual(code.count("run_cmd"), 0)
        self.assertIn("elab", code)

    def test_line_numbers_are_kept(self):
        text = '/- one\ntwo -/\n"three\nfour"\nfive\n'
        self.assertEqual(project.mask_lean(text).count("\n"), text.count("\n"))


class LintTests(unittest.TestCase):
    def test_the_kernel_bypass_is_rejected_on_every_count(self):
        problems = lint("set_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n  addDecl d\n")
        text = "\n".join(problems)
        for word in ("set_option debug.skipKernelTC", "run_cmd", "addDecl"):
            self.assertIn(word, text)
        self.assertTrue(problems[0].startswith("A.lean:1 "), problems)

    def test_metaprogramming_commands_are_rejected(self):
        for text in ("elab x : term => 1", "macro x : term => `(1)", "syntax x : term",
                     "declare_simple_tactic foo", "initialize foo : IO.Ref Nat ← IO.mkRef 0",
                     "#eval show IO Unit from pure ()", "simproc s (x) := fun _ => none",
                     "meta def f := 1", "open Lean in theorem x : True := trivial",
                     "theorem x : True := by run_tac pure ()", "@[tactic foo] def bar := 1",
                     "attribute [command_elab foo] bar", "def f := Lean.Environment.addDeclCore"):
            self.assertTrue(lint(text), text)

    def test_unknown_or_hidden_options_are_rejected(self):
        for text in ("set_option «debug».skipKernelTC true", "set_option weak.debug.skipKernelTC true",
                     "set_option compiler.extract_closed false", "set_option quotPrecheck false"):
            self.assertTrue(lint(text), text)

    def test_ordinary_code_passes(self):
        text = ("@[elab_as_elim, simp] theorem x : True := trivial\n"
                "set_option maxHeartbeats 400000 in\n"
                "set_option backward.isDefEq.respectTransparency false in\n"
                "theorem y : ∑' n, f' n = 0 := sorry_free\n"
                "-- run_cmd in a comment\n/-- `elab` in a docstring -/\ndef z := \"macro\"\n")
        self.assertEqual(lint(text), [])

    def test_local_notation_for_shorthand_passes(self):
        text = 'set_option quotPrecheck false in\nlocal notation "cell[" d "]" =>\n  {x : Fin d → ℝ | True}\n'
        self.assertEqual(lint(text), [])
        self.assertEqual(lint('local infixl:65 " +ₚ " => f\n'), [])

    def test_global_or_scoped_notation_is_rejected(self):
        self.assertTrue(lint('notation "c" => 1\n'))
        self.assertTrue(lint('scoped infixl:65 " +ₚ " => f\n'))

    def test_a_papers_package_may_use_scoped_notation(self):
        text = project.mask_lean('scoped infixl:72 " ⬝ " => dotProduct\n')
        inside = Path("examples/Foo/Challenges/Papers/Foo/Main.lean")
        self.assertEqual(mfg.metaprogramming_problems(inside, text), [])
        self.assertTrue(mfg.metaprogramming_problems(inside, project.mask_lean('infixl:72 " ⬝ " => f\n')))
        self.assertTrue(mfg.metaprogramming_problems(Path("lean/MFG/A.lean"), text))


class HeaderTests(unittest.TestCase):
    def test_a_comment_cant_hide_an_import_and_each_on_a_line_counts(self):
        text = "/- import Evil -/ import Mathlib import Lean\n-- import X\nimport «Batteries».Data\ntheorem x"
        self.assertEqual(project.header_imports(text), ["Mathlib", "Lean", "Batteries.Data"])

    def test_imports_stop_at_the_first_command(self):
        self.assertEqual(project.header_imports("import Mathlib\n\ntheorem import_x : True := trivial\n"),
                         ["Mathlib"])


class ImportRootTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        for folder in ("lean", "Challenges"):
            (self.root / folder).mkdir()

    def write(self, module, text):
        path = project.module_path(self.root, module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def test_mathlib_and_its_dependencies_pass(self):
        self.write("AnalysisBase.Lp.A", "import Mathlib\nimport Batteries.Data.List\nimport Aesop\n")
        self.assertEqual(mfg.import_problems(self.root), [])

    def test_lean_and_unknown_roots_are_rejected(self):
        self.write("AnalysisBase.Lp.A", "import Mathlib\nimport Lean\n")
        self.write("AnalysisBase.Lp.B", "/- x -/ import Evil.Thing\n")
        problems = mfg.import_problems(self.root)
        self.assertEqual(len(problems), 2, problems)
        self.assertTrue(all("isn't Mathlib" in p for p in problems))

    def test_a_challenge_may_not_import_a_mathlib_dependency_directly(self):
        self.write("Challenges.AnalysisBase.Lp.A", "import Mathlib\nimport Qq\n")
        problems = mfg.import_problems(self.root)
        self.assertEqual(len(problems), 1, problems)
        self.assertIn("Mathlib, Spec and Interface only", problems[0])

    def test_metaprogramming_stops_the_build_before_it_runs(self):
        self.write("AnalysisBase.Lp.A", "import Mathlib\nrun_cmd pure ()\n")
        self.assertTrue(mfg.build_refusals(self.root))
        with self.assertRaises(RuntimeError):
            mfg.build_all(self.root)

    def test_a_sorry_alone_doesnt_stop_the_build(self):
        self.write("AnalysisBase.Lp.A", "import Mathlib\ntheorem x : False := sorry\n")
        self.assertEqual(mfg.build_refusals(self.root), [])
        self.assertEqual(len(mfg.source_problems(self.root)), 1)

    def test_challenges_are_scanned_but_may_use_sorry(self):
        self.write("Challenges.AnalysisBase.Lp.A", "import Mathlib\ntheorem x : False := by sorry\n")
        self.assertEqual(mfg.source_problems(self.root), [])
        self.write("Challenges.AnalysisBase.Lp.B", "import Mathlib\naxiom x : False\nelab x : term => 1\n")
        self.assertEqual(len(mfg.source_problems(self.root)), 2)


if __name__ == "__main__":
    unittest.main()
