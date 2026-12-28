"""Tests of the pre-flight check, on small temporary git repositories."""
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import book  # noqa: E402
import preflight  # noqa: E402
import project  # noqa: E402

STRUCTURE = """
[[part]]
id = "IA"
title = "Analysis"
library = "AnalysisBase"
[[part.chapter]]
folder = "Lp"
title = "Lp"
[[part]]
id = "II"
title = "MFG"
library = "MFG"
[[part]]
id = "III"
title = "Papers"
library = "Papers"
"""
CHALLENGE = "Challenges.AnalysisBase.Lp.T"
THEOREM = "AnalysisBase.Lp.tails"


def note(statement="All tails vanish.", **front):
    fields = {"type": "theorem", "title": "Tails", "summary": "s", "tags": [], "aliases": [],
              "lean": [THEOREM], "challenge": CHALLENGE, "sources": [], "authored_by": ["codex"],
              **front}
    text = "---\n"
    for key, value in fields.items():
        if value is None:
            continue
        text += (value[4:] if isinstance(value, str) and value.startswith("RAW:")
                 else f"{key}: {json.dumps(value)}")
        text += "\n"
    return text + f"---\n\n## Statement\n\n{statement}\n\n## Fidelity\n\nNone.\n"


def raw(line):
    return "RAW:" + line


CONFIG = {"challenge_module": CHALLENGE, "solution_module": "AnalysisBase.Lp.T",
          "theorem_names": [THEOREM], "permitted_axioms": ["propext"]}


LEAN = """/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A challenge
-/

namespace AnalysisBase.Lp

end AnalysisBase.Lp
"""


class Fixture(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        r = self.root
        for sub in ("vault/AnalysisBase/Lp", "vault/Papers", "Challenges/AnalysisBase/Lp", "tasks",
                    "bibliography", "book"):
            (r / sub).mkdir(parents=True)
        (r / "book/structure.toml").write_text(STRUCTURE, encoding="utf-8")
        (r / "bibliography/x.bib").write_text("@book{known2020,\n title={x}\n}\n", encoding="utf-8")
        (r / "vault/AnalysisBase/Lp/Other.md").write_text(
            note(lean=["A.other"], type="definition", challenge=None), encoding="utf-8")
        self.git("init", "-q", "-b", "main")
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "base")
        self.git("switch", "-q", "-c", "work/X")

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text if isinstance(text, str) else json.dumps(text), encoding="utf-8")

    def add_note(self, text, name="Tails"):
        self.write(f"vault/AnalysisBase/Lp/{name}.md", text)

    def add_config(self, config=None, name="T", lean=True):
        self.write(f"Challenges/AnalysisBase/Lp/{name}.json", CONFIG if config is None else config)
        if lean:
            self.write(f"Challenges/AnalysisBase/Lp/{name}.lean", LEAN)

    def run_preflight(self, **kwargs):
        return preflight.preflight(self.root, **kwargs)

    def assertProblem(self, fragment, problems=None):
        problems = self.run_preflight() if problems is None else problems
        self.assertTrue(any(fragment in p for p in problems), (fragment, problems))


class GoodPacket(Fixture):
    def test_a_clean_packet_passes(self):
        self.add_note(note())
        self.add_config()
        self.assertEqual(self.run_preflight(), [])

    def test_only_changed_files_are_checked(self):
        self.git("switch", "-q", "main")
        self.write("vault/AnalysisBase/Lp/Broken.md", "no front matter")
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "x")
        self.git("switch", "-q", "work/X")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "merge", "-q", "main")
        self.assertEqual(self.run_preflight(), [])
        self.assertProblem("no front matter", self.run_preflight(everything=True))

    def test_committed_work_is_checked(self):
        self.add_note(note(lean="A.b"))
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "x")
        self.assertProblem("`lean` must be a list")


class FrontMatterTests(Fixture):
    def test_single_backslash_in_title_is_refused(self):
        self.add_note(note(title=raw(r'title: "A map $f: X \to Y$"')))
        self.assertProblem("control character")

    def test_invalid_json_escape_is_refused(self):
        self.add_note(note(title=raw(r'title: "The $\sigma$-algebra"')))
        self.assertProblem("double every backslash")
        self.assertProblem("isn't JSON")

    def test_doubled_backslash_passes(self):
        self.add_note(note(title=raw(r'title: "A map $f: X \\to Y$"')))
        self.add_config()
        self.assertEqual(self.run_preflight(), [])

    def test_unquoted_value_is_refused(self):
        self.add_note(note(summary=raw("summary: plain words")))
        self.assertProblem("string needs double quotes")


class ListFieldTests(Fixture):
    def test_lean_as_string_is_refused(self):
        self.add_note(note(lean="AnalysisBase.Lp.tails"))
        self.assertProblem("`lean` must be a list of strings")

    def test_sources_tags_aliases_must_be_lists(self):
        for key in ("sources", "tags", "aliases"):
            self.add_note(note(**{key: "known2020"}))
            self.assertProblem(f"`{key}` must be a list")

    def test_authored_by_may_be_a_string_or_a_list(self):
        for value in ("codex", ["codex"]):
            self.add_note(note(authored_by=value))
            self.add_config()
            self.assertEqual(self.run_preflight(), [])

    def test_lists_pass(self):
        self.add_note(note(sources=["known2020"], tags=["a"], aliases=["b"]))
        self.add_config()
        self.assertEqual(self.run_preflight(), [])


class StatementTests(Fixture):
    def test_top_level_list_after_a_blank_line_passes(self):
        text = "Let $f$ be good.\n\n- it vanishes\n- it is small\n"
        self.assertEqual(book.check_statement(text), [])
        self.add_note(note(statement=text))
        self.add_config()
        self.assertEqual(self.run_preflight(), [])

    def test_indented_list_item_is_refused(self):
        for text in ("- one\n  - two", "Intro.\n\n\t* two", "Intro.\n\n  - two"):
            self.assertTrue(book.check_statement(text), text)
        self.add_note(note(statement="- one\n  - two"))
        self.assertProblem("Statement contains nested lists")

    def test_list_after_a_blank_line_renders_as_a_list(self):
        out = book.statement_to_latex("Intro.\n\n- a\n- b\n", {})
        self.assertIn("\\begin{itemize}\n\\item a\n\\item b\n\\end{itemize}", out)
        self.assertTrue(out.startswith("Intro."))

    def test_code_is_refused(self):
        self.add_note(note(statement="Use `Lean` here."))
        self.assertProblem("Statement contains code or Lean")


class ConfigTests(Fixture):
    def test_wrong_keys_are_refused(self):
        self.add_note(note())
        self.add_config({"module": CHALLENGE, "target": THEOREM, "theorems": [THEOREM]})
        problems = self.run_preflight()
        self.assertProblem("missing challenge_module, solution_module, theorem_names", problems)
        self.assertProblem("permitted_axioms", problems)

    def test_theorem_names_must_be_a_list(self):
        self.add_config({**CONFIG, "theorem_names": THEOREM})
        self.assertProblem("`theorem_names` must be a list")

    def test_module_must_match_the_path(self):
        self.add_note(note())
        self.add_config({**CONFIG, "challenge_module": "Challenges.AnalysisBase.Lp.Other"})
        self.assertProblem("path is Challenges.AnalysisBase.Lp.T")

    def test_lean_file_must_exist(self):
        self.add_note(note())
        self.add_config(lean=False)
        self.assertProblem("no T.lean beside")


class TargetNoteTests(Fixture):
    def test_target_without_a_note_is_refused(self):
        self.add_config({**CONFIG, "theorem_names": [THEOREM, "AnalysisBase.Lp.more"]})
        self.add_note(note())
        problems = self.run_preflight()
        self.assertProblem("target AnalysisBase.Lp.more has no note", problems)
        self.assertEqual(len(problems), 1)

    def test_a_note_already_in_the_repository_counts(self):
        self.add_config({**CONFIG, "theorem_names": ["A.other"]})
        self.assertEqual(self.run_preflight(), [])

    def test_note_names_a_declaration_that_isnt_a_target(self):
        self.add_config()
        self.add_note(note(lean=[THEOREM, "AnalysisBase.Lp.extra"]))
        self.assertProblem("AnalysisBase.Lp.extra isn't a target of " + CHALLENGE)

    def test_note_names_a_challenge_with_no_configuration(self):
        self.add_note(note())
        self.assertProblem(f"challenge {CHALLENGE} has no configuration")

    def test_challenge_must_be_in_the_notes_chapter(self):
        self.write("Challenges/MFG/Lp/T.json", {**CONFIG, "challenge_module": "Challenges.MFG.Lp.T"})
        self.write("Challenges/MFG/Lp/T.lean", "import Mathlib\n")
        self.add_note(note(challenge="Challenges.MFG.Lp.T"))
        self.assertProblem("isn't in this note's part and chapter")


class NoteShapeTests(Fixture):
    def test_unknown_type_is_refused(self):
        self.add_note(note(type="lemma"))
        self.assertProblem("unknown type 'lemma'")

    def test_chapter_must_be_in_the_structure(self):
        self.write("vault/AnalysisBase/Nowhere/N.md", note(challenge=None, type="definition"))
        self.assertProblem("chapter Nowhere isn't in book/structure.toml")

    def test_missing_statement_section_is_refused(self):
        self.add_note("---\ntype: \"definition\"\ntitle: \"T\"\nlean: []\n---\n\n## Fidelity\n\nx\n")
        self.assertProblem("no `## Statement` section")

    def test_missing_link_and_source_are_refused(self):
        self.add_note(note(statement="See [[Nothing]].", sources=["nokey"]))
        self.add_config()
        problems = self.run_preflight()
        self.assertProblem("link to missing note Nothing", problems)
        self.assertProblem("source nokey isn't in the bibliography", problems)

    def test_untracked_files_count(self):
        self.add_note(note(type="lemma"))
        self.assertTrue(self.run_preflight())

    def test_other_vault_files_are_ignored(self):
        self.write("vault/2026-11-19.md", "scratch")
        self.write("vault/_templates/N.md", "scratch")
        self.assertEqual(self.run_preflight(), [])


if __name__ == "__main__":
    unittest.main()


class UnprintableTests(unittest.TestCase):
    """Characters pdfLaTeX can't set stop the book, so the pre-flight names them."""

    def test_symbols_and_subscripts_are_named_once_each(self):
        self.assertEqual(preflight.unprintable("The dual of c₀ is ℓ¹, and ℓ∞ too"), ["₀", "ℓ", "∞"])

    def test_accents_dashes_and_quotes_pass(self):
        self.assertEqual(preflight.unprintable("Eberlein–Šmulian, Gâteaux’s “C¹” case × 2…"), [])

    def test_latex_passes(self):
        self.assertEqual(preflight.unprintable(r"Non-Separability of $\ell^\infty$"), [])
