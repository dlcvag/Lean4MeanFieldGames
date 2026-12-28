"""Tests of the outline of a Lean file and of the search of declarations, which read text only."""
import os
import sqlite3
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import leanread  # noqa: E402

SOURCE = '''/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
-/
import Mathlib

/-!
# Tails
-/

namespace AnalysisBase.Lp

variable {n : ℕ}

/-- A value with a default binder. -/
def shift (k : ℕ := 3) (m : ℕ) : ℕ :=
  k + m

/-- All tails vanish. -/
@[simp]
theorem tails (n : ℕ) (h : (0 : ℤ) ≤ 1) :
    |(n : ℤ)| = n := by
  -- theorem hidden (x : ℕ) : x = x := rfl
  simp /- a comment /- nested -/ with := inside -/

private lemma helper : "a := b" = "a := b" := rfl

def parity : ℕ → Bool
  | 0 => true
  | n + 1 => !parity n

structure Pair where
  /-- The first. -/
  left : ℕ
  right : ℕ := 0

instance : Inhabited Pair := ⟨⟨0, 0⟩⟩

section Inner

@[to_additive (attr := simp) add_tail]
theorem mul_tail : True := trivial

theorem _root_.Outside.thing : True := trivial

end Inner

end AnalysisBase.Lp
'''


def by_name(parsed):
    return {one.name: one for one in parsed.declarations}


class BlankTests(unittest.TestCase):
    def test_comments_and_strings_become_spaces_and_positions_stay(self):
        code, spans = leanread.blank(SOURCE)
        self.assertEqual(len(code), len(SOURCE))
        self.assertEqual(code.count("\n"), SOURCE.count("\n"))
        for hidden in ("hidden", "nested", "a := b", "All tails"):
            self.assertNotIn(hidden, code)
        self.assertIn("theorem tails", code)
        self.assertEqual(sum(1 for _, _, doc in spans if doc), 3)

    def test_a_primed_name_is_not_a_character(self):
        code, _ = leanread.blank("theorem a' : f' '\"' = x := rfl -- c\n")
        self.assertIn("theorem a' : f'", code)
        self.assertNotIn("c", code.split("rfl")[1])

    def test_an_unclosed_comment_runs_to_the_end(self):
        code, spans = leanread.blank("def a := 1\n/- open\ntheorem b : True := trivial\n")
        self.assertNotIn("theorem", code)
        self.assertEqual(len(spans), 1)


class ReadTests(unittest.TestCase):
    def setUp(self):
        self.parsed = leanread.read(SOURCE)
        self.found = by_name(self.parsed)

    def test_names_take_the_open_namespaces(self):
        self.assertEqual(self.found["tails"].full, "AnalysisBase.Lp.tails")
        self.assertEqual(self.found["mul_tail"].full, "AnalysisBase.Lp.mul_tail")  # A section adds nothing.
        self.assertEqual(self.found["_root_.Outside.thing"].full, "Outside.thing")
        self.assertEqual(self.parsed.imports, ["Mathlib"])
        self.assertEqual(self.parsed.module_doc, "# Tails")

    def test_a_statement_stops_where_its_proof_starts(self):
        tails = self.found["tails"]
        self.assertTrue(tails.statement.startswith("@[simp]\ntheorem tails"))
        self.assertTrue(tails.statement.endswith("|(n : ℤ)| = n"))  # A bar that is an absolute value.
        self.assertEqual(tails.doc, "All tails vanish.")
        self.assertEqual(tails.line, 20)
        self.assertEqual(self.found["helper"].statement, 'private lemma helper : "a := b" = "a := b"')
        self.assertTrue(self.found["helper"].private)
        self.assertEqual(self.found["helper"].doc, "")

    def test_a_definition_and_a_structure_keep_their_body(self):
        self.assertIn("k + m", self.found["shift"].statement)
        self.assertIn("| n + 1 => !parity n", self.found["parity"].statement)
        self.assertIn("right : ℕ := 0", self.found["Pair"].statement)
        self.assertNotIn("instance", self.found["Pair"].statement)

    def test_an_instance_with_no_name_and_a_named_additive_form(self):
        instance = [one for one in self.parsed.declarations if one.kind == "instance"][0]
        self.assertEqual((instance.name, instance.full), ("", ""))
        self.assertEqual(instance.statement, "instance : Inhabited Pair")
        self.assertEqual(self.found["mul_tail"].also, ("AnalysisBase.Lp.add_tail",))

    def test_a_pattern_matching_theorem_stops_at_its_first_case(self):
        parsed = leanread.read("theorem f : ∀ n : ℕ, n = n\n  | 0 => rfl\n  | n + 1 => rfl\n")
        self.assertEqual(parsed.declarations[0].statement, "theorem f : ∀ n : ℕ, n = n")


class OutlineTests(unittest.TestCase):
    def test_an_outline_has_the_statements_and_no_proof(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "T.lean"
            path.write_text(SOURCE, encoding="utf-8")
            text = leanread.outline(path, "T.lean")
            for kept in ("theorem tails", "All tails vanish.", "namespace AnalysisBase.Lp",
                         "variable {n : ℕ}", "private lemma helper", "imports: Mathlib", "left : ℕ"):
                self.assertIn(kept, text)
            for gone in ("simp /-", "hidden", "trivial", "rfl"):
                self.assertNotIn(gone, text)
            plain = leanread.outline(path, "T.lean", docs=False, private=False)
            self.assertNotIn("All tails vanish.", plain)
            self.assertNotIn("helper", plain)


class SearchTests(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.path = Path(self.folder.name) / "T.lean"
        self.path.write_text(SOURCE, encoding="utf-8")
        self.files = [("library", "AnalysisBase.Lp.T", self.path, "lean/AnalysisBase/Lp/T.lean")]
        self.db = leanread.open_index(Path(self.folder.name) / "index" / "one.sqlite")
        self.addCleanup(self.db.close)
        leanread.refresh(self.db, self.files)

    def names(self, *words, **options):
        return [one["name"] for one in leanread.search(self.db, list(words), **options)[0]]

    def test_every_word_must_be_in_the_name_whatever_the_case(self):
        self.assertEqual(self.names("TAIL"), ["AnalysisBase.Lp.add_tail", "AnalysisBase.Lp.mul_tail",
                                              "AnalysisBase.Lp.tails"])
        self.assertEqual(self.names("tail", "mul"), ["AnalysisBase.Lp.mul_tail"])
        self.assertEqual(self.names("a_tail"), [])  # An underscore is itself, not any character.
        self.assertEqual(self.names("Outside.thing"), ["Outside.thing"])

    def test_a_name_that_ends_with_the_word_comes_first(self):
        self.assertEqual(self.names("tail")[0], "AnalysisBase.Lp.add_tail")
        found, total = leanread.search(self.db, ["tail"], limit=1)
        self.assertEqual((len(found), total), (1, 3))

    def test_statements_and_kinds(self):
        self.assertEqual(self.names("vanish"), [])
        self.assertEqual(self.names("vanish", statements=True), ["AnalysisBase.Lp.tails"])
        self.assertEqual(self.names("a", kind="structure"), ["AnalysisBase.Lp.Pair"])
        one = leanread.search(self.db, ["helper"])[0][0]
        self.assertEqual((one["path"], one["line"], one["private"]), ("lean/AnalysisBase/Lp/T.lean", 25, 1))
        self.assertNotIn("", self.names())  # The instance with no name isn't indexed.

    def test_the_index_follows_the_files(self):
        self.assertEqual(leanread.refresh(self.db, self.files), 0)  # Nothing changed, so nothing is read.
        self.path.write_text(SOURCE + "\ntheorem later : True := trivial\n", encoding="utf-8")
        self.assertEqual(leanread.refresh(self.db, self.files), 1)
        self.assertEqual(self.names("later"), ["later"])
        self.assertEqual(len(self.names("tails")), 1)  # And nothing is listed twice.
        leanread.refresh(self.db, [])
        self.assertEqual(self.names("tail"), [])

    def test_an_index_that_cannot_be_written_is_kept_in_memory(self):
        blocked = Path(self.folder.name) / "blocked"
        blocked.write_text("a file, where a folder is wanted", encoding="utf-8")
        db = leanread.open_index(blocked / "index.sqlite")
        self.addCleanup(db.close)
        leanread.refresh(db, self.files)
        self.assertEqual(len(leanread.search(db, ["tails"])[0]), 1)

    def test_an_index_of_another_version_is_built_again(self):
        path = Path(self.folder.name) / "index" / "one.sqlite"
        self.db.execute("update meta set value = 'old' where key = 'version'")
        self.db.commit()
        again = leanread.open_index(path)
        self.addCleanup(again.close)
        self.assertEqual(again.execute("select count(*) from decls").fetchone()[0], 0)

    def test_the_folder_of_the_indexes_can_be_set(self):
        before = os.environ.get(leanread.INDEX_VARIABLE)
        os.environ[leanread.INDEX_VARIABLE] = self.folder.name
        try:
            self.assertEqual(leanread.index_root(), Path(self.folder.name))
        finally:
            if before is None:
                del os.environ[leanread.INDEX_VARIABLE]
            else:
                os.environ[leanread.INDEX_VARIABLE] = before


if __name__ == "__main__":
    unittest.main()
