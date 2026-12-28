"""Tests of written proofs: their parts, their checks and their LaTeX."""
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import proofs  # noqa: E402


def note(id, type="theorem", lean=None, statement="A statement.", chapter="Lp"):
    return SimpleNamespace(id=id, type=type, title=id.replace("-", " "), lean=lean or [],
                           library="AnalysisBase", chapter=chapter, statement=statement,
                           front={})


def edge(a, b, kind):
    return {"from": a, "to": b, "kind": kind}


TEXT = """---
note: "T"
lean_digest: "sha256:abc"
authored_by: ["claude"]
routine: ["X.trivial"]
---

<!-- generated:start -->
## Theorem

Old.
<!-- generated:end -->

## Standard results used

Superadditivity.

## Lemmas

### A scalar inequality
Lean: `X.helper`

For all $a$, $a \\le a$.

*Proof.* Trivial, by `le_refl`.

## Proof

By the lemma and [[U]].
"""


class PartsTests(unittest.TestCase):
    def setUp(self):
        self.notes = {n.id: n for n in [
            note("T", lean=["X.t"]), note("U", lean=["X.u"]), note("D", "definition", ["X.d"]),
            note("E", "definition", ["X.e"]), note("P", "definition", ["X.p"])]}
        self.decls = {"X.t": {"proof_reaches": ["X.u", "X.p"], "proof_digest": "sha256:abc",
                              "proof_helpers": ["_private.X.Mod.0.X.helper", "X.trivial"]}}
        self.edges = [edge("T", "D", "statement"), edge("D", "E", "reads"),
                      edge("U", "E", "statement"), edge("T", "U", "proof")]

    def test_prerequisites_split_between_statement_and_proof(self):
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges)
        self.assertEqual(parts, {"statement": ["E", "D"], "proof": ["P"], "used": ["U"]})

    def test_parse_reads_the_written_sections_and_lemmas(self):
        front, sections = proofs.parse(TEXT)
        self.assertEqual(front["note"], "T")
        self.assertEqual(sorted(sections), ["Lemmas", "Proof", "Standard results used"])
        [lemma] = proofs.lemmas(sections["Lemmas"])
        self.assertEqual(lemma["title"], "A scalar inequality")
        self.assertEqual(lemma["lean"], ["X.helper"])
        self.assertEqual(lemma["statement"], "For all $a$, $a \\le a$.")
        self.assertEqual(lemma["proof"], "Trivial, by `le_refl`.")

    def test_a_current_proof_has_no_problems(self):
        front, sections = proofs.parse(TEXT)
        self.assertEqual(proofs.problems(self.notes["T"], front, sections, self.decls), [])

    def test_problems_name_a_stale_digest_and_a_missing_helper(self):
        front, sections = proofs.parse(TEXT.replace('routine: ["X.trivial"]', "routine: []"))
        self.decls["X.t"]["proof_digest"] = "sha256:new"
        self.assertEqual(proofs.problems(self.notes["T"], front, sections, self.decls), [
            "is out of date: the Lean proof changed since it was written",
            "covers no helper X.trivial: state it as a lemma, give it a lemma page "
            "(`mfg.py proofs --new-lemma`), or list it as routine"])

    def with_upstream(self):
        self.decls["X.t"]["proof_upstream"] = [
            {"name": "le_refl", "module": "Mathlib.Order.Defs", "kind": "theorem"},
            {"name": "MeasureTheory.measure_mono", "module": "Mathlib.MeasureTheory.Measure",
             "kind": "theorem"},
            {"name": "Real", "module": "Mathlib.Data.Real.Basic", "kind": "definition"},
            {"name": "Real.instField", "module": "Mathlib.Data.Real.Basic", "kind": "theorem",
             "instance": True}]

    def record(self, text=TEXT):
        front, sections = proofs.parse(text)
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges)
        return proofs.record(self.notes["T"], parts, front, sections, self.decls)

    def test_the_record_lists_what_the_proof_rests_on_and_checks_its_citations(self):
        self.with_upstream()
        rec = self.record()
        self.assertEqual(rec["theorems_used"], ["U"])
        self.assertEqual(rec["helpers"], [{"name": "X.helper", "covered_by": "A scalar inequality"},
                                          {"name": "X.trivial", "covered_by": "routine"}])
        self.assertEqual([(c["place"], c["kind"], c["target"], c["verified"])
                          for c in rec["citations"]],
                         [("Lemmas: A scalar inequality", "lean", "le_refl", True),
                          ("Proof", "note", "U", True)])
        self.assertEqual(rec["unmentioned"], ["MeasureTheory.measure_mono"])
        self.assertEqual(proofs.citation_problems(rec, self.decls, self.notes["T"]), [])
        self.assertTrue(proofs.record_text(rec).endswith("}\n"))

    def test_a_name_may_leave_out_an_open_namespace(self):
        self.with_upstream()
        rec = self.record(TEXT.replace("By the lemma", "By `measure_mono`, the lemma"))
        [cite] = [c for c in rec["citations"] if c["target"] == "measure_mono"]
        self.assertEqual(cite["resolves_to"],
                         [{"name": "MeasureTheory.measure_mono", "as": "upstream"}])
        self.assertEqual(rec["unmentioned"], [])

    def test_a_citation_of_what_the_proof_does_not_use_is_a_problem(self):
        self.with_upstream()
        text = TEXT.replace("By the lemma and [[U]].",
                            "By `Invented.lemma`, [[D]], [[Other]] and `f x`.")
        rec = self.record(text)
        self.assertEqual(proofs.citation_problems(rec, self.decls, self.notes["T"]), [
            "cites `Invented.lemma` in Proof, which the proof doesn't use",
            "cites [[Other]] in Proof, which the proof doesn't use and its prerequisites "
            "don't list"])

    def test_citations_are_not_checked_against_an_old_export(self):
        rec = self.record()
        self.assertEqual(proofs.citation_problems(rec, self.decls, self.notes["T"]),
                         ["the export predates `proof_upstream`: export again to check its "
                          "citations"])

    def test_refresh_replaces_only_the_generated_part(self):
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges)
        block = proofs.generated_block(self.notes["T"], self.notes, parts)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "T.proof.md"
            path.write_text(TEXT, encoding="utf-8")
            text = proofs.refresh(path, block)
        self.assertNotIn("Old.", text)
        self.assertIn("### Used in the statement", text)
        self.assertIn("**Theorem** (U, [[U]]).", text)
        self.assertEqual(proofs.parse(text)[1], proofs.parse(TEXT)[1])

    def test_latex_links_restated_notes_and_names_the_others(self):
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges)
        front, sections = proofs.parse(TEXT.replace("[[U]]", "[[U]] and [[Elsewhere]]"))
        tex = proofs.latex(self.notes["T"], self.notes, parts, front, sections, [])
        self.assertIn(r"\notelink{res:U}{U}", tex)
        self.assertIn("and Elsewhere", tex)
        self.assertIn(r"\texttt{le\_\allowbreak{}refl}", tex)
        self.assertIn(r"\begin{lemma}[{A scalar inequality}]", tex)
        self.assertIn(r"\href{../book_of_results.pdf\#res:T}{in the book}", tex)

    def test_the_book_of_proofs_keeps_each_proofs_labels_apart(self):
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges)
        front, sections = proofs.parse(TEXT)
        entry = (self.notes["T"], parts, front, sections, [])
        tex = proofs.book_latex([("Analysis", "Lp spaces", [entry]),
                                 ("Analysis", "Sobolev", [entry])], self.notes, {})
        self.assertEqual(tex.count(r"\part{"), 1)
        self.assertEqual(tex.count(r"\chapter{"), 2)
        self.assertIn(r"\hypertarget{proof:T}{}", tex)
        self.assertIn(r"\label{p0-0:res:T}", tex)
        self.assertIn(r"\label{p1-0:res:T}", tex)
        self.assertIn(r"\notelink{p0-0:res:U}{U}", tex)
        self.assertNotIn(r"\label{res:", tex)
        # Links to the book of results go to another file, and keep their names.
        self.assertIn(r"\href{book_of_results.pdf\#res:T}{in the book}", tex)
        self.assertIn(r"\subsection{Proof}", tex)

    def test_a_proof_record_links_what_the_proof_uses_and_has_no_prose(self):
        self.decls["X.t"]["module"] = "AnalysisBase.Lp.T"
        self.decls["X.t"]["proof_upstream"] = [
            {"name": "le_refl", "module": "Mathlib.Order.Basic", "kind": "theorem"},
            {"name": "instX", "module": "Mathlib.X", "kind": "def", "instance": True},
            {"name": "instY", "module": "Mathlib.X", "kind": "def", "instance": True},
            {"name": "Mathlib.Tactic.Ring.add_pf", "module": "Mathlib.Tactic.Ring.Basic",
             "kind": "theorem"},
            {"name": "Eq.mpr", "module": "Init.Core", "kind": "def"},
            {"name": "TauCeti.lemma", "module": "TauCeti.A", "kind": "theorem"}]
        parts = proofs.contents(self.notes["T"], self.notes, self.decls, self.edges,
                                proofs.index(self.notes, self.edges))
        self.assertEqual(parts, proofs.contents(self.notes["T"], self.notes, self.decls,
                                                self.edges))
        page = proofs.record_page(self.notes["T"], parts, self.decls)
        self.assertFalse(proofs.written(page))
        self.assertTrue(proofs.written(TEXT))
        front, sections = proofs.parse(page)
        self.assertEqual((front["note"], front["lean_digest"], sections), ("T", "sha256:abc", {}))
        self.assertIn("The record of the Lean proof of [[T]]", page)
        self.assertIn("- `X.t`, in `AnalysisBase.Lp.T`", page)
        self.assertIn("### Used in the statement\n\n- [[E]]\n- [[D]]", page)
        self.assertIn("### Used only in the proof\n\n- [[P]]", page)
        self.assertIn("## Theorems used in the proof\n\n- [[U]]", page)
        self.assertIn("## Theorems of Mathlib and TauCeti used directly\n\n"
                      "- Mathlib.Order (1): `le_refl`\n- TauCeti.A (1): `TauCeti.lemma`\n\n"
                      "The proof also uses 4 other declarations", page)
        self.assertNotIn("add_pf", page)
        # Prerequisites are linked, not restated: that is a written proof's generated part.
        self.assertNotIn("A statement.", page)

    def test_a_page_is_written_if_anything_but_the_tools_text_is_on_it(self):
        sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools" / "dashboard"))
        import history
        import workqueue
        block = "<!-- generated:start -->\nGenerated.\n<!-- generated:end -->\n"
        cases = {
            '---\nnote: "T"\n---\n\n' + block: False,
            '---\nnote: "T"\n---\n\n' + block + "\n\n": False,
            '---\nnote: "T"\n---\n\nAbove the block.\n\n' + block: True,
            '---\nnote: "T"\n---\n\n' + block + "\n## Proof\n\nBelow.\n": True,
            '---\nnote: "T"\nauthored_by: []\n---\n\n' + block: True,
            "": False,
        }
        for text, expected in cases.items():
            self.assertEqual(proofs.written(text), expected, text)
            self.assertEqual(workqueue.written_proof(text), expected, text)
            self.assertEqual(history.written_proof(text), expected, text)
            self.assertTrue(proofs.written(text, beside_json=True))
            self.assertTrue(workqueue.written_proof(text, beside_json=True))
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "T.proof.md"
            page.write_text('---\nnote: "T"\n---\n\n' + block, encoding="utf-8")
            self.assertFalse(proofs.page_written(page))
            (Path(tmp) / "T.proof.json").write_text("{}\n", encoding="utf-8")
            self.assertTrue(proofs.page_written(page))

    def test_only_a_checked_proof_of_the_project_has_a_page(self):
        decls = {"X.t": {}}
        proved = {"formal_evidence": "proof checked", "origin": "local"}
        self.assertTrue(proofs.wants_record(proved, self.notes["T"], decls))
        self.assertFalse(proofs.wants_record({**proved, "origin": "Mathlib"}, self.notes["T"],
                                             decls))
        self.assertFalse(proofs.wants_record({**proved, "formal_evidence": "stated"},
                                             self.notes["T"], decls))
        self.assertFalse(proofs.wants_record(proved, self.notes["T"], {}))
        self.assertFalse(proofs.wants_record(proved, self.notes["D"], {"X.d": {}}))


if __name__ == "__main__":
    unittest.main()


HELPER = "_private.X.Mod.0.X.helper"
HELPERS = {
    HELPER: {"module": "AnalysisBase.Lp.Mod", "signature": "X.helper : True",
             "helper_uses": ["X.deep"], "proof_helpers": ["X.deep"], "proof_reaches": ["X.u"],
             "proof_upstream": [], "proof_digest": "sha256:h"},
    "X.deep": {"module": "AnalysisBase.Lp.Mod", "signature": "X.deep : True",
               "helper_uses": [], "proof_helpers": [], "proof_reaches": [],
               "proof_upstream": [], "proof_digest": "sha256:d"},
    "X.trivial": {"module": "AnalysisBase.Lp.Mod", "signature": "X.trivial : True",
                  "helper_uses": [], "proof_helpers": [], "proof_reaches": [],
                  "proof_upstream": [], "proof_digest": "sha256:t"},
}

LEMMA = """---
lemma: "Helper"
title: "A scalar inequality"
lean: ["X.helper"]
lean_digest: "sha256:h"
authored_by: ["claude"]
routine: ["X.deep"]
---

## Statement

For all $a$, $a \\le a$.

## Proof

By [[U]], and `X.deep`.
"""

THEOREM = """---
note: "T"
lean_digest: "sha256:abc"
authored_by: ["claude"]
routine: ["X.trivial"]
---

## Lemmas

None: the scalar inequality is [[Helper.lemma]].

## Proof

By [[Helper.lemma]] and [[U]].
"""


class LemmaPageTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.notes = {n.id: n for n in [note("T", lean=["X.t"]), note("U", lean=["X.u"])]}
        self.decls = {"X.t": {"proof_reaches": ["X.u"], "proof_digest": "sha256:abc",
                              "helper_uses": [HELPER, "X.trivial"], "proof_upstream": [],
                              "proof_helpers": [HELPER, "X.deep", "X.trivial"]}}

    def page(self, name="Helper", text=LEMMA):
        path = self.root / "vault/_proofs/_lemmas/AnalysisBase/Lp" / f"{name}.lemma.md"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def ctx(self):
        return proofs.lemma_context(self.root, HELPERS)

    def test_without_pages_a_proof_covers_every_helper_it_reaches(self):
        needed, pages = proofs.theorem_needs(self.notes["T"], self.decls, self.ctx())
        self.assertEqual((needed, pages), ({"X.helper", "X.deep", "X.trivial"}, set()))

    def test_a_lemma_page_takes_its_helper_and_what_that_reaches(self):
        self.page()
        ctx = self.ctx()
        self.assertEqual(proofs.theorem_needs(self.notes["T"], self.decls, ctx),
                         ({"X.trivial"}, {"Helper"}))
        self.assertEqual(proofs.lemma_needs("Helper", ctx), ({"X.deep"}, set()))

    def test_a_current_lemma_page_has_no_problems(self):
        self.page()
        ctx = self.ctx()
        self.assertEqual(proofs.lemma_problems("Helper", ctx), [])
        rec = proofs.lemma_record("Helper", ctx, self.notes)
        self.assertEqual(rec["theorems_used"], ["U"])
        self.assertTrue(all(c["verified"] for c in rec["citations"]))
        self.assertEqual(proofs.lemma_citation_problems(rec), [])

    def test_a_lemma_page_out_of_date_or_incomplete(self):
        self.page(text=LEMMA.replace('"sha256:h"', '"sha256:old"').replace(
            'routine: ["X.deep"]', "routine: []").replace("A scalar inequality", ""))
        self.assertEqual(proofs.lemma_problems("Helper", self.ctx()), [
            "has no title",
            "is out of date: the Lean proof changed since it was written",
            "covers no helper X.deep: give it a lemma page or list it as routine"])

    def test_a_proof_citing_a_lemma_page_need_not_prove_its_helper(self):
        self.page()
        ctx = self.ctx()
        front, sections = proofs.parse(THEOREM)
        self.assertEqual(proofs.problems(self.notes["T"], front, sections, self.decls, ctx), [])
        parts = {"statement": [], "proof": [], "used": ["U"]}
        rec = proofs.record(self.notes["T"], parts, front, sections, self.decls, ctx)
        self.assertEqual(rec["lemma_pages"], ["Helper"])
        self.assertEqual([h["name"] for h in rec["helpers"]], ["X.trivial"])
        self.assertTrue(all(c["verified"] for c in rec["citations"]))

    def test_without_the_page_the_citation_and_the_helper_are_problems(self):
        front, sections = proofs.parse(THEOREM)
        ctx = self.ctx()
        self.assertIn("covers no helper X.helper: state it as a lemma, give it a lemma page "
                      "(`mfg.py proofs --new-lemma`), or list it as routine",
                      proofs.problems(self.notes["T"], front, sections, self.decls, ctx))
        parts = {"statement": [], "proof": [], "used": ["U"]}
        rec = proofs.record(self.notes["T"], parts, front, sections, self.decls, ctx)
        self.assertIn("cites [[Helper.lemma]] in Proof, a lemma page that covers no helper the "
                      "proof needs", proofs.citation_problems(rec, self.decls, self.notes["T"]))

    def test_an_export_without_helper_records_falls_back(self):
        old = {"X.t": {k: v for k, v in self.decls["X.t"].items() if k != "helper_uses"}}
        self.assertIsNone(proofs.theorem_needs(self.notes["T"], old, self.ctx()))
        self.assertIsNone(proofs.theorem_needs(self.notes["T"], self.decls,
                                               proofs.lemma_context(self.root, {})))

    def test_two_pages_may_not_cover_one_helper(self):
        self.page()
        self.page("Again", LEMMA.replace('lemma: "Helper"', 'lemma: "Again"'))
        [problem] = self.ctx()["problems"]
        self.assertIn("covers X.helper, which Again covers too", problem)

    def test_a_page_comes_after_the_pages_it_rests_on(self):
        self.page()
        self.page("Deep", LEMMA.replace('lemma: "Helper"', 'lemma: "Deep"').replace(
            'lean: ["X.helper"]', 'lean: ["X.deep"]'))
        ctx = self.ctx()
        self.assertEqual(proofs.lemma_needs("Helper", ctx), (set(), {"Deep"}))
        self.assertEqual(proofs.lemma_order(["Helper", "Deep"], ctx), ["Deep", "Helper"])

    def test_the_generated_part_shows_the_lean_and_the_book_proves_it_first(self):
        path = self.page()
        ctx = self.ctx()
        text = proofs.refresh(path, proofs.lemma_block("Helper", ctx))
        self.assertIn("- `X.helper`, in `AnalysisBase.Lp.Mod`", text)
        self.assertIn("```lean\nX.helper : True\n```", text)
        self.assertEqual(proofs.parse(text)[1]["Statement"], "For all $a$, $a \\le a$.")
        front, sections = proofs.parse(THEOREM)
        parts = {"statement": [], "proof": [], "used": ["U"]}
        entry = (self.notes["T"], parts, front, sections, [])
        tex = proofs.book_latex([("Analysis", "Lp spaces", [entry], ["Helper"])], self.notes, {},
                                lemma_ctx=ctx)
        self.assertLess(tex.index("Lemma: A scalar inequality"), tex.index("Proof of T"))
        self.assertIn("Lemma (A scalar inequality)", tex)

    def test_a_lemma_page_goes_in_the_chapter_of_its_module(self):
        self.assertEqual(proofs.module_place("AnalysisBase.Spec.Lp.Holder"), ("AnalysisBase", "Lp"))
        self.assertEqual(proofs.module_place("Papers.GomesUcer2026.Main"),
                         ("Papers", "GomesUcer2026"))
