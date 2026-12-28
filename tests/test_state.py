"""Tests of tools/state.py, the computed "Current state" block. Run with: python3 -m unittest"""
import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import state  # noqa: E402

HEADER = ("id,type,title,part,chapter,origin,lean_declaration,lean_module,challenge,note,"
          "book_fragment,formal_evidence,check_result,review,work,label,in_book_of_results,"
          "in_status_edition,problems\n")


def row(name, kind, part, evidence, review, book):
    cells = [name, kind, "t", part, "C", "", "", "", "", "", "", evidence, "", review, "", "",
             book, "", ""]
    return ",".join(cells) + "\n"


def make(root: Path, agents: str = "intro\n" + state.START + "\nold\n" + state.END + "\noutro\n"):
    (root / "lean" / "AnalysisBase" / "Lp").mkdir(parents=True)
    (root / "lean" / "AnalysisBase" / "A.lean").write_text("a\nb\n")
    (root / "lean" / "AnalysisBase" / "Lp" / "B.lean").write_text("a\n")
    (root / "lean" / "MFG").mkdir()
    package = root / "examples" / "Slug"
    (package / "lean" / "Papers").mkdir(parents=True)
    (package / "lean" / "Papers" / "P.lean").write_text("x\ny\nz\n")
    (package / ".lake" / "lean").mkdir(parents=True)
    (package / ".lake" / "lean" / "Skip.lean").write_text("never counted\n")
    (package / "Challenges").mkdir()
    (package / "Challenges" / "C.lean").write_text("c\n")
    (package / "lakefile.toml").write_text("")
    (root / "docs").mkdir()
    (root / "docs" / "ledger.csv").write_text(
        HEADER
        + row("a", "theorem", "AnalysisBase", "proof checked", "approved", "yes")
        + row("b", "theorem", "AnalysisBase", "stated", "pending", "no")
        + row("c", "definition", "AnalysisBase", "defined", "pending", "yes")
        + row("d", "theorem", "Papers", "proof checked", "stale", "no"))
    (root / "tasks").mkdir()
    for name, status in (("A", "done"), ("B", "done"), ("C", "claimed"), ("_template", "open")):
        (root / "tasks" / f"{name}.toml").write_text(f'status = "{status}"\n')
    (root / "AGENTS.md").write_text(agents)
    subprocess.run(("git", "init", "-q"), cwd=root, check=True)
    subprocess.run(("git", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                    "--allow-empty", "-m", "x"), cwd=root, check=True)


def run(root, **kw):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = state.run(root, **kw)
    return code, out.getvalue()


class StateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def test_numbers(self):
        _, text = run(self.root)
        self.assertIn("| `AnalysisBase` | 2 | 3 |", text)
        self.assertIn("| `MFG` | 0 | 0 |", text)
        self.assertIn("| `Slug` | 1 | 3 | 1 |", text)  # The .lake folder is not counted.
        self.assertIn("4 notes, 3 of them theorems, and 2 theorems have a checked proof", text)
        self.assertIn("1 approved, 1 stale, 2 pending", text)
        self.assertIn("2 are in the book of results", text)
        self.assertIn("| AnalysisBase | 3 | 2 | 1 | 1 approved, 2 pending |", text)
        self.assertIn("| Papers | 1 | 1 | 1 | 1 stale |", text)
        self.assertIn("Tasks: 3 in all (1 claimed, 2 done).", text)  # `_template` is skipped.
        self.assertRegex(text, r"Newest commit: \d{4}-\d\d-\d\d\.")

    def test_print_changes_nothing(self):
        before = (self.root / "AGENTS.md").read_text()
        run(self.root)
        self.assertEqual((self.root / "AGENTS.md").read_text(), before)

    def test_write_replaces_only_the_block_and_is_idempotent(self):
        self.assertEqual(run(self.root, write=True)[0], 0)
        first = (self.root / "AGENTS.md").read_text()
        self.assertTrue(first.startswith("intro\n" + state.START))
        self.assertTrue(first.endswith(state.END + "\noutro\n"))
        self.assertNotIn("old", first)
        self.assertIn("| `AnalysisBase` | 2 | 3 |", first)
        self.assertEqual(run(self.root, write=True)[0], 0)
        self.assertEqual((self.root / "AGENTS.md").read_text(), first)

    def test_check_detects_a_stale_block(self):
        self.assertEqual(run(self.root, check=True)[0], 1)
        run(self.root, write=True)
        self.assertEqual(run(self.root, check=True)[0], 0)
        (self.root / "lean" / "MFG" / "New.lean").write_text("x\n")
        self.assertEqual(run(self.root, check=True)[0], 1)

    def test_missing_or_broken_markers_are_an_error_and_nothing_is_appended(self):
        for text in ("no markers\n", state.START + "\n", state.END + "\n" + state.START + "\n",
                     state.START + state.END + state.START + state.END):
            (self.root / "AGENTS.md").write_text(text)
            for kw in ({"write": True}, {"check": True}):
                code, out = run(self.root, **kw)
                self.assertEqual(code, 2)
                self.assertIn("exactly one", out)
                self.assertEqual((self.root / "AGENTS.md").read_text(), text)


if __name__ == "__main__":
    unittest.main()
