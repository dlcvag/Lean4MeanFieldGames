"""Tests of the mechanical fixes of what the text checks of Lean files refuse."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import leanfix  # noqa: E402
import leanstyle  # noqa: E402

HEADER = leanfix.HEADER_TEXT.format(year=2026)
LONG = "theorem aesm (hρ : Continuous ρ) (hm : AEStronglyMeasurable m (cylinderMeasure d T)) (hq : Continuous q) :"


def fix(line: str) -> list[str] | None:
    text = HEADER + "\n/-! # T -/\n\n" + line + "\n"
    new, fixed, left = leanfix.fix_text(text)
    if left:
        return None
    return new.split("\n")[len(text.split("\n")) - 2:-1] if fixed else [line]


class WrapCodeTests(unittest.TestCase):
    def check(self, line: str, expected: list[str]):
        new = fix(line)
        self.assertEqual(new, expected)
        self.assertTrue(all(len(one) <= leanfix.LIMIT for one in new))
        self.assertEqual("".join(line.split()), "".join("".join(new).split()))

    def test_a_signature_breaks_between_binders(self):
        self.check(LONG, ["theorem aesm (hρ : Continuous ρ) (hm : AEStronglyMeasurable m (cylinderMeasure d T))",
                          "    (hq : Continuous q) :"])

    def test_tactics_after_by_move_to_their_own_block(self):
        line = "  have heq : deriv (fun s => p s * deriv v1 s) t = q t * v1 t + r t * v2 t := by linarith [hv1 t ht, hv2 t ht]"
        self.check(line, ["  have heq : deriv (fun s => p s * deriv v1 s) t = q t * v1 t + r t * v2 t := by",
                          "    linarith [hv1 t ht, hv2 t ht]"])

    def test_after_an_inline_by_only_a_bracket_is_broken(self):
        line = ("  have h : A := by simpa using foo_bar_baz (aaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbb) "
                "ccccccccccccccccccccccc (dddddddddddd eeeeeeeeeeee)")
        new = fix(line)
        self.assertEqual(new[0], "  have h : A := by")  # The whole block moves: nothing after `by` is parted from it.
        self.assertTrue(new[1].startswith("    simpa using foo_bar_baz"))
        blocked = "  exact foo (by simp) " + "a" * 30 + " " + "b" * 30 + " " + "c" * 30
        self.assertEqual(len(fix(blocked)), 2)

    def test_a_string_is_never_broken(self):
        line = '  logInfo "' + "word " * 25 + '"'
        self.assertIsNone(fix(line))

    def test_a_bullet_stays_with_its_tactic(self):
        line = "  · exact foo_bar_baz_qux (aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb) cccccccccccccccccccccccc d"
        new = fix(line)
        self.assertTrue(new[0].startswith("  · exact"))
        self.assertTrue(all(one.startswith("      ") for one in new[1:]))

    def test_a_trailing_comment_moves_above_its_line(self):
        line = "  simp only [foo_bar, baz_qux, quux_corge, grault_garply]  -- " + "why " * 15
        new = fix(line)
        self.assertEqual(new, ["  -- " + ("why " * 15).strip(), "  simp only [foo_bar, baz_qux, quux_corge, grault_garply]"])


class WrapTextTests(unittest.TestCase):
    def test_a_docstring_line_wraps_at_a_space_outside_code(self):
        text = HEADER + "\n/-! # T\n" + "word " * 18 + "`code that must stay whole` tail tail\n-/\n"
        new, fixed, left = leanfix.fix_text(text)
        self.assertEqual((len(fixed), left), (1, []))
        self.assertIn("`code that must stay whole`", new)
        self.assertTrue(all(len(line) <= leanfix.LIMIT for line in new.split("\n")))

    def test_a_comment_line_keeps_its_mark(self):
        text = HEADER + "\n/-! # T -/\n\n  -- " + "word " * 25 + "\n"
        new, _, _ = leanfix.fix_text(text)
        wrapped = [line for line in new.split("\n") if "word" in line]
        self.assertEqual(len(wrapped), 2)
        self.assertTrue(all(line.startswith("  -- ") for line in wrapped))

    def test_a_line_with_a_link_is_left(self):
        text = HEADER + "\n/-! # T\nSee https://example.org/" + "a" * 100 + "\n-/\n"
        self.assertEqual(leanfix.fix_text(text)[1:], ([], []))


class HeaderTests(unittest.TestCase):
    def test_a_missing_header_is_added_and_another_is_left(self):
        new, fixed, _ = leanfix.fix_text("import Mathlib\n\n/-! # T -/\n", year=2027)
        self.assertTrue(leanstyle.HEADER.match(new))
        self.assertIn("Copyright (c) 2027", new)
        self.assertEqual(fixed, ["1: added the copyright header"])
        adapted = "/-\nCopyright 2026 Someone Else\n-/\nimport Mathlib\n"
        self.assertEqual(leanfix.fix_text(adapted), (adapted, [], []))


class FilesTests(unittest.TestCase):
    def test_only_what_the_branch_added_is_fixed(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / "lean" / "AnalysisBase" / "Lp" / "T.lean"
            path.parent.mkdir(parents=True)
            old = HEADER + "\n/-! # T -/\n\n" + LONG + "\n  True := trivial\n"
            added = LONG.replace("aesm", "second")
            path.write_text(old + "\n" + added + "\n  True := trivial\n", encoding="utf-8")
            rel = "lean/AnalysisBase/Lp/T.lean"
            fixed, left = leanfix.fix_files(root, [rel, "README.md"], lambda _rel: old, write=False)
            self.assertEqual((list(fixed), left), ([rel], {}))
            self.assertEqual(len(fixed[rel]), 1)
            self.assertIn(LONG, path.read_text(encoding="utf-8"))  # A dry run writes nothing.
            leanfix.fix_files(root, [rel], lambda _rel: old)
            text = path.read_text(encoding="utf-8")
            self.assertIn(LONG, text)  # What the file already had is the backlog's.
            self.assertNotIn(added, text)
            fixed, _ = leanfix.fix_files(root, [rel], None)
            self.assertEqual(len(fixed[rel]), 1)
            self.assertFalse(any(len(line) > leanfix.LIMIT for line in path.read_text(encoding="utf-8").split("\n")))


if __name__ == "__main__":
    unittest.main()
