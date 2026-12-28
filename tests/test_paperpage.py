"""Tests of tools/paperpage.py. Run with: python3 -m unittest discover -s tests"""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import paperpage  # noqa: E402

HEADER = ("id,type,title,part,chapter,origin,lean_declaration,lean_module,challenge,note,"
          "book_fragment,formal_evidence,check_result,review,work,label,in_book_of_results,"
          "in_status_edition,problems\n")
ROWS = [
    "P-Def,definition,A setting,Papers,Good2020,local,Good.Setting,,,,,defined,,approved,,,,,",
    "P-Main,theorem,Existence (Theorem 1.2),Papers,Good2020,local,Good.main,Papers.Good2020.Main,"
    "Challenges.Papers.Good2020.Main,,,proof checked,pass,approved,,,,,",
    "P-Open,theorem,Uniqueness (Theorem 1.3),Papers,Good2020,local,Good.unique,Papers.Good2020.Main,"
    "Challenges.Papers.Good2020.Main,,,stated,,pending,,,,,",
    "P-Example,theorem,An example (Example 2.1),Papers,Good2020,local,Good.example,"
    "Papers.Good2020.Main,Challenges.Papers.Good2020.Main,,,proof checked,pass,approved,,,,,",
    "Other,theorem,Elsewhere,Papers,Other2021,local,Other.t,,,,,proof checked,pass,approved,,,,,",
]
REGISTRY = '''
slug = "Good2020"
kind = "paper"
citekey = "good2020"
title = "A Good Paper"
arxiv = "2001.00001"
source_file = ""
source_sha256 = ""

[[theorem]]
label = "thm:main"
note = "P-Main"
correspondence = "restricted"
derivation = "Stated on the torus | only."

[[theorem]]
label = "thm:unique"
note = "P-Open"
correspondence = "exact"

[[finding]]
id = "GOOD-SIGN"
kind = "source-error"
status = "open"
where = "Theorem 1.2, line 10"

[[finding]]
id = "GOOD-OLD"
kind = "deviation"
status = "closed"
where = "Remark 3"
'''
README = "# Good2020\n\nBy hand, above.\n\n" + paperpage.START + "\nold\n" + paperpage.END + "\n\nBy hand, below.\n"


class PaperPageTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "docs").mkdir()
        (self.root / "docs" / "ledger.csv").write_text(HEADER + "\n".join(ROWS) + "\n", encoding="utf-8")
        (self.root / "paper_registry").mkdir()
        (self.root / "paper_registry" / "Good2020.toml").write_text(REGISTRY, encoding="utf-8")
        self.package = self.root / "examples" / "Good2020"
        proofs = self.package / "lean" / "Papers" / "Good2020"
        proofs.mkdir(parents=True)
        (proofs / "NonVacuity.lean").write_text("/-!\n# The hypotheses can hold\n-/\n", encoding="utf-8")
        (proofs / "Main.lean").write_text("/-!\n# Main\n-/\n", encoding="utf-8")
        (self.package / "Challenges" / "Papers" / "Good2020").mkdir(parents=True)
        (self.package / "Challenges" / "Papers" / "Good2020" / "Main.json").write_text("{}", encoding="utf-8")
        (self.package / "README.md").write_text(README, encoding="utf-8")
        vault = self.root / "vault" / "Papers" / "Good2020"
        vault.mkdir(parents=True)
        (vault / "P-Example.md").write_text(
            '---\nsummary: "Explicit data satisfy the hypotheses."\n---\nSee [[P-Main]] and [[P-Def|the setting]].\n',
            encoding="utf-8")

    def run_quietly(self, **kwargs):
        with contextlib.redirect_stdout(io.StringIO()) as said:
            code = paperpage.run(self.root, **kwargs)
        return code, said.getvalue()

    def test_the_table_has_one_row_per_theorem_of_this_paper_with_its_three_statuses(self):
        block = paperpage.render(self.root, "Good2020")
        self.assertIn("Of the 3 results tracked here, 2 are proved, 2 pass", block)
        self.assertIn("| `Good.main` | Proved | pass | approved | restricted |", block)
        self.assertIn("| `Good.unique` | Open: stated, not proved here | not run | pending | exact |", block)
        self.assertNotIn("Elsewhere", block)
        self.assertIn("1 definitions of this package, 1 of them approved", block)

    def test_a_restriction_is_listed_and_a_bar_in_it_cannot_break_a_table(self):
        block = paperpage.render(self.root, "Good2020")
        self.assertIn("**thm:main**", block)
        self.assertIn("(restricted): Stated on the torus | only.", block)
        self.assertNotIn("thm:unique**", block)

    def test_examples_and_witness_modules_are_linked_from_what_they_concern(self):
        block = paperpage.render(self.root, "Good2020")
        self.assertIn("### Examples and witnesses", block)
        self.assertIn("lean/Papers/Good2020/NonVacuity.lean`", block)
        self.assertIn("The hypotheses can hold.", block)
        self.assertIn("Explicit data satisfy the hypotheses.", block)
        self.assertIn("It concerns [Existence (Theorem 1.2)]", block)
        self.assertNotIn("Main.lean`]", block)

    def test_only_open_findings_are_listed(self):
        block = paperpage.render(self.root, "Good2020")
        self.assertIn("records 2 findings about the paper, 1 of them open", block)
        self.assertIn("`GOOD-SIGN` (source-error)", block)
        self.assertNotIn("GOOD-OLD", block)

    def test_a_registry_that_names_no_note_is_said_to_record_no_correspondence(self):
        (self.root / "paper_registry" / "Good2020.toml").write_text('slug = "Good2020"\n', encoding="utf-8")
        block = paperpage.render(self.root, "Good2020")
        self.assertIn("| not recorded |", block)
        self.assertIn("doesn't yet name the note of any result", block)

    def test_write_replaces_only_the_block_writes_the_metadata_and_is_idempotent(self):
        self.assertEqual(self.run_quietly(check=True)[0], 1)
        self.assertEqual(self.run_quietly(write=True)[0], 0)
        text = (self.package / "README.md").read_text(encoding="utf-8")
        self.assertTrue(text.startswith("# Good2020\n\nBy hand, above.\n\n" + paperpage.START))
        self.assertTrue(text.endswith(paperpage.END + "\n\nBy hand, below.\n"))
        self.assertNotIn("\nold\n", text)
        meta = (self.package / "formalization.yaml").read_text(encoding="utf-8")
        self.assertIn('  - note: "P-Main"', meta)
        self.assertIn('    proof: "proof checked"', meta)
        self.assertIn('    correspondence: ["restricted"]', meta)
        self.assertIn('challenge_configurations: ["examples/Good2020/Challenges/Papers/Good2020/Main.json"]', meta)
        self.assertIn('verify: "python3 tools/mfg.py verify-paper Good2020"', meta)
        code, said = self.run_quietly(write=True)
        self.assertEqual((code, said.strip()), (0, "papers: already current."))
        self.assertEqual(self.run_quietly(check=True)[0], 0)

    def test_check_sees_a_ledger_change(self):
        self.run_quietly(write=True)
        ledger = self.root / "docs" / "ledger.csv"
        ledger.write_text(ledger.read_text(encoding="utf-8").replace("stated,,pending", "proof checked,pass,approved"),
                          encoding="utf-8")
        code, said = self.run_quietly(check=True)
        self.assertEqual(code, 1)
        self.assertIn("examples/Good2020/README.md is out of date", said)
        self.assertIn("examples/Good2020/formalization.yaml is out of date", said)

    def test_a_readme_without_markers_is_reported_and_left_alone(self):
        (self.package / "README.md").write_text("# Good2020\n", encoding="utf-8")
        code, said = self.run_quietly(write=True)
        self.assertEqual(code, 2)
        self.assertIn("needs exactly one", said)
        self.assertEqual((self.package / "README.md").read_text(encoding="utf-8"), "# Good2020\n")


if __name__ == "__main__":
    unittest.main()
