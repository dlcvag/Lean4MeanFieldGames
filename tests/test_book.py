"""Tests of the Statement grammar and the Markdown-to-LaTeX converter."""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import book  # noqa: E402


class GrammarTests(unittest.TestCase):
    def test_plain_statement_passes(self):
        self.assertEqual(book.check_statement("Let $p > 1$. Then *this* holds."), [])

    def test_rejected_forms(self):
        for bad in ("# Heading", "Use `lean` here", "| a | b |", "- one\n  - two", "<b>x</b>",
                    "An unmatched $x", ""):
            self.assertTrue(book.check_statement(bad), bad)

    def test_unbalanced_braces_in_maths_rejected(self):
        self.assertTrue(book.check_statement("Let $u\\in L^p_{\\mathrm{loc}(\\mathbb R)$."))
        self.assertEqual(book.check_statement("Let $\\{x\\}\\subset L^p_{\\mathrm{loc}}$."), [])

    def test_wrapped_inline_maths_is_kept(self):
        tex = book.statement_to_latex("with $\\sigma=\\mathcal H^n\nx$ here", {})
        self.assertIn("\\mathcal H^n\nx$", tex)

    def test_top_level_list_after_a_blank_line_is_not_nested(self):
        self.assertEqual(book.check_statement("Let $f$ be good.\n\n- one\n- two\n"), [])
        self.assertTrue(book.check_statement("Let $f$ be good.\n\n- one\n  - two\n"))

    def test_characters_latex_cant_print_are_rejected(self):
        self.assertTrue(book.check_statement("Let it be σ-finite."))
        self.assertEqual(book.check_statement("Let it be $\\sigma$-finite, by Hölder–Riesz."), [])

    def test_vertical_bar_in_link_text_rejected(self):
        self.assertTrue(book.check_statement(r"See [[Norm|$\|f\|_p$]]."))

    def test_vertical_bar_outside_links_allowed(self):
        self.assertEqual(book.check_statement(r"Here $|x| > R$, and [[Norm|$\Vert f \Vert$]]."), [])


class ConversionTests(unittest.TestCase):
    def test_maths_in_a_heading_has_a_plain_text_for_the_bookmarks(self):
        self.assertEqual(book.heading("Measure theory and $L^p$ spaces"),
                         r"Measure theory and \texorpdfstring{$L^p$}{Lp} spaces")

    def test_a_long_title_has_a_shorter_running_head(self):
        self.assertIsNone(book.mark_title("Short title"))
        short = book.mark_title("Existence and structure for first-order time-dependent mean-field games")
        self.assertEqual(short, r"Existence and structure for first-order\ldots")
        self.assertEqual(book.marked("chapter", "Short title"), r"\chapter{Short title}")
        self.assertTrue(book.marked("section", "word " * 20).endswith(r"\ldots}"))

    def test_a_formula_with_a_long_unbreakable_stretch_is_fitted_to_the_line(self):
        long = r"$\int_Q \bigl(\sum_i \partial_{x_i} b_i(x, s)\bigr)^2 m(x, s)\,dx\,ds \le C$"
        self.assertTrue(book.inline(long, {}).startswith(r"\fitmath{"))
        self.assertEqual(book.inline("$a \\le b$", {}), "$a \\le b$")

    def test_a_path_or_name_can_break_at_a_slash_underscore_or_dot(self):
        self.assertEqual(book.escape_text("a/b.c_d"), r"a/\allowbreak{}b.\allowbreak{}c\_\allowbreak{}d")

    def test_emphasis_spans_maths(self):
        self.assertEqual(book.inline("*tails in $L^p$*", {}), r"\emph{tails in $L^p$}")

    def test_star_and_underscore_in_maths_untouched(self):
        self.assertEqual(book.inline("Then $f * g_i$ and $h * k$.", {}), "Then $f * g_i$ and $h * k$.")

    def test_text_is_escaped(self):
        self.assertEqual(book.inline("50% of a_b & c", {}), r"50\% of a\_\allowbreak{}b \& c")

    def test_link_with_alias(self):
        self.assertEqual(book.inline("[[X|the $L^p$ space]]", {}), r"\notelink{res:X}{the $L^p$ space}")

    def test_link_without_alias_prints_title(self):
        self.assertEqual(book.inline("[[X]]", {"X": "Title"}), r"\notelink{res:X}{Title}")

    def test_display_maths(self):
        out = book.statement_to_latex("Then\n$$\na < b\n$$\nholds.", {})
        self.assertIn("\\[\n\\adjustbox{max width=\\linewidth}{$\\displaystyle a < b$}\n\\]", out)

    def test_order_follows_dependencies(self):
        self.assertEqual(book.order_notes(["A", "B"], {"A": {"B"}}), ["B", "A"])

    def test_circular_order_rejected(self):
        with self.assertRaises(ValueError):
            book.order_notes(["A", "B"], {"A": {"B"}, "B": {"A"}})


PAPER = """slug = "Paper2020"
title = "A *Paper* on 50% of $L^p$"
citekey = "paperKey2020"
arxiv = "2001.00001"
source_sha256 = "0123456789abcdef"
inventory_reviewed_at_sha = ""

[[theorem]]
label = "thm:b"
required = true
note = "Zeta"
correspondence = "exact"
derivation = ""

[[theorem]]
label = "thm:a"
required = true
note = "Alpha"
correspondence = "restricted"
derivation = ""
"""
STRUCTURE = """
[[part]]
id = "IA"
title = "Analysis"
library = "AnalysisBase"
[[part.chapter]]
folder = "Notation"
title = "Notation and conventions"
front = true
[[part.chapter]]
folder = "Lp"
title = "Lp spaces"
[[part]]
id = "III"
title = "Papers"
library = "Papers"
"""


def note(library, chapter, kind, links=()):
    return SimpleNamespace(library=library, chapter=chapter, type=kind, front={}, links=list(links))


class CoverageTests(unittest.TestCase):
    def theorem(self, correspondence, derivation=""):
        return {"note": "N", "correspondence": correspondence, "derivation": derivation}

    def test_exact_counts_only_once_admitted(self):
        self.assertTrue(book.covers(self.theorem("exact"), {"N": {"in_book": True}}))
        self.assertFalse(book.covers(self.theorem("exact"), {"N": {"in_book": False}}))

    def test_an_empty_or_missing_note_never_counts(self):
        self.assertFalse(book.covers({"note": "", "correspondence": "exact"}, {}))

    def test_a_differing_statement_needs_a_derivation(self):
        records = {"N": {"in_book": True}}
        self.assertFalse(book.covers(self.theorem("generalized"), records))
        self.assertFalse(book.covers(self.theorem("generalized", "Lean.name"), records),
                         "a name that resolves to no admitted note isn't a checked derivation")

    def test_a_derivation_counts_only_as_the_declaration_of_an_admitted_note(self):
        records = {"N": {"in_book": True, "lean_declaration": "Lean.general"},
                   "C": {"in_book": True, "lean_declaration": "Lean.corollary"},
                   "D": {"in_book": False, "lean_declaration": "Lean.unreviewed"}}
        self.assertTrue(book.covers(self.theorem("generalized", "Lean.corollary"), records))
        self.assertTrue(book.covers(self.theorem("mismatch", "Lean.corollary"), records))
        self.assertFalse(book.covers(self.theorem("generalized", "Lean.unreviewed"), records))
        self.assertFalse(book.covers(self.theorem("generalized", "This.Is.Not.A.Declaration"), records))

    def test_restricted_or_unstated_never_counts(self):
        records = {"N": {"in_book": True}}
        self.assertFalse(book.covers(self.theorem("restricted", "Lean.name"), records))
        self.assertFalse(book.covers(self.theorem("not-stated", "Lean.name"), records))

    def test_line_counts_required_results_and_admits_an_unreviewed_inventory(self):
        paper = {"theorem": [{"required": True, **self.theorem("exact")},
                             {"required": True, "note": "Other", "correspondence": "exact"},
                             {"required": False, "note": "Spare", "correspondence": "exact"}]}
        records = {"N": {"in_book": True}}
        self.assertEqual(book.coverage_line(paper, records),
                         "Coverage: 1 of 2 main theorems, in an inventory not yet reviewed.")
        paper["inventory_reviewed_at_sha"] = "abc"
        self.assertIn("not yet reviewed", book.coverage_line(paper, records),
                      "a review with no source hash to match isn't a review of this source")
        paper["source_sha256"] = "def"
        self.assertIn("not yet reviewed", book.coverage_line(paper, records),
                      "a review of an earlier source file doesn't count")
        paper["source_sha256"] = "abc"
        self.assertEqual(book.coverage_line(paper, records), "Coverage: 1 of 2 main theorems.")

    def test_no_inventory_is_said_outright(self):
        self.assertIn("no inventory", book.coverage_line({}, {}))


class PaperVolumeTests(unittest.TestCase):
    def test_a_volume_has_the_paper_and_every_shared_note_it_uses(self):
        notes = {"Main": note("Papers", "P", "theorem", ["Space"]), "Own": note("Papers", "P", "definition"),
                 "Space": note("AnalysisBase", "Sobolev", "definition", ["Measure"]),
                 "Measure": note("AnalysisBase", "Domains", "definition"),
                 "Lemma": note("AnalysisBase", "Lp", "theorem"),
                 "Unrelated": note("AnalysisBase", "Lp", "theorem"),
                 "Other": note("Papers", "Q", "theorem")}
        records = {n: {"needs": []} for n in notes}
        records["Main"]["needs"] = ["Lemma"]
        self.assertEqual(book.paper_volume("P", records, notes), {"Main", "Own", "Space", "Measure", "Lemma"})

    def test_a_link_to_a_missing_note_is_left_out(self):
        notes = {"Main": note("Papers", "P", "theorem", ["Gone"])}
        self.assertEqual(book.paper_volume("P", {"Main": {"needs": []}}, notes), {"Main"})


class PaperOrderTests(unittest.TestCase):
    def test_definitions_then_the_inventorys_order(self):
        notes = {"Zeta": note("Papers", "P", "theorem"), "Alpha": note("Papers", "P", "theorem"),
                 "Stray": note("Papers", "P", "theorem"), "Def": note("Papers", "P", "definition")}
        paper = {"theorem": [{"note": "Zeta"}, {"note": "Alpha"}]}
        records = {n: {} for n in notes}
        self.assertEqual(book.paper_order(list(notes), {}, notes, paper, records),
                         ["Def", "Zeta", "Alpha", "Stray"])

    def test_a_definition_follows_those_it_uses(self):
        notes = {"A": note("Papers", "P", "definition"), "B": note("Papers", "P", "definition")}
        records = {n: {} for n in notes}
        self.assertEqual(book.paper_order(["A", "B"], {"A": {"B"}}, notes, {}, records), ["B", "A"])

    def test_a_definition_follows_what_its_body_reaches(self):
        notes = {"A": note("Papers", "P", "definition"), "B": note("Papers", "P", "definition")}
        records = {"A": {"needs": ["B"]}, "B": {}}
        self.assertEqual(book.paper_order(["A", "B"], {}, notes, {}, records), ["B", "A"])

    def test_a_definition_follows_what_its_statement_links_to(self):
        notes = {"A": note("Papers", "P", "definition", ["B"]), "B": note("Papers", "P", "definition")}
        self.assertEqual(book.paper_order(["A", "B"], {}, notes, {}, {"A": {}, "B": {}}), ["B", "A"])

    def test_a_link_outside_the_chapter_is_ignored(self):
        notes = {"A": note("Papers", "P", "definition", ["Elsewhere"]), "B": note("Papers", "P", "definition")}
        self.assertEqual(book.paper_order(["A", "B"], {}, notes, {}, {"A": {}, "B": {}}), ["A", "B"])

    def test_links_in_a_cycle_give_way_to_real_dependencies(self):
        notes = {"A": note("Papers", "P", "definition", ["B"]), "B": note("Papers", "P", "definition", ["A"])}
        records = {"A": {}, "B": {"needs": ["A"]}}
        self.assertEqual(book.paper_order(["A", "B"], {}, notes, {}, records), ["A", "B"])
        records = {"A": {"needs": ["B"]}, "B": {}}
        self.assertEqual(book.paper_order(["A", "B"], {}, notes, {}, records), ["B", "A"])

    def test_a_statement_dependency_overrides_the_inventory(self):
        notes = {"Zeta": note("Papers", "P", "theorem"), "Alpha": note("Papers", "P", "theorem")}
        paper = {"theorem": [{"note": "Zeta"}, {"note": "Alpha"}]}
        self.assertEqual(book.paper_order(list(notes), {"Zeta": {"Alpha"}}, notes, paper, {"Zeta": {}, "Alpha": {}}),
                         ["Alpha", "Zeta"])


class DocumentTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        (self.root / "book/_template").mkdir(parents=True)
        (self.root / "book/_template/preamble.tex").write_text("PREAMBLE\n", encoding="utf-8")
        (self.root / "book/structure.toml").write_text(STRUCTURE, encoding="utf-8")
        (self.root / "paper_registry").mkdir()
        (self.root / "paper_registry/Paper2020.toml").write_text(PAPER, encoding="utf-8")
        self.notes = {"Alpha": note("Papers", "Paper2020", "theorem"),
                      "Zeta": note("Papers", "Paper2020", "theorem"),
                      "Def": note("Papers", "Paper2020", "definition"),
                      "Inner": note("AnalysisBase", "Lp", "theorem"),
                      "Apart": note("AnalysisBase", "Lp", "theorem")}
        self.records = {n: {"in_status_edition": True, "in_book": n == "Zeta", "label": "",
                            "label_detail": "", "refutation": None} for n in self.notes}

    def status_edition(self, **kwargs):
        context = {"commit": "abc", "mathlib": "def", "time": "now"}
        return book.document(self.root, self.records, self.notes, {}, "status", context, **kwargs)

    def test_a_front_chapter_comes_before_the_first_part(self):
        self.notes["Symbols"] = note("AnalysisBase", "Notation", "definition")
        self.records["Symbols"] = dict(self.records["Inner"])
        tex, order = self.status_edition()
        self.assertLess(tex.index(r"\chapter*{Notation and conventions}"), tex.index(r"\bookpart"))
        self.assertEqual(order[0], "Symbols")
        self.assertEqual(tex.count("Notation and conventions}"), 2)  # The heading and its toc line.

    def test_paper_chapter_has_its_title_citation_version_and_coverage(self):
        tex, _ = self.status_edition()
        self.assertIn(r"\chapter{A \emph{Paper} on 50\% of \texorpdfstring{$L^p$}{Lp}}", tex)
        self.assertNotIn(r"\chapter{Paper2020}", tex)
        self.assertIn(r"\cite{paperKey2020}", tex)
        self.assertIn("arXiv:2001.00001", tex)
        self.assertIn("0123456789ab", tex)
        self.assertIn("Coverage: 1 of 2 main theorems, in an inventory not yet reviewed.", tex)
        self.assertIn(r"\bibliography{mfgv10_nn,proposed}", tex)

    def test_paper_chapter_names_its_title_and_authors(self):
        (self.root / "bibliography").mkdir(exist_ok=True)
        (self.root / "bibliography" / "mfgv10_nn.bib").write_text(
            "@article{paperKey2020,\n  title = {A {{Paper}} on Things},\n"
            "  author = {Gomes, Diogo A. and Ricciardi, Michele and Ucer, Melih},\n"
            "  year = 2020\n}\n", encoding="utf-8")
        tex, _ = self.status_edition()
        self.assertIn(r"\emph{A {{Paper}} on Things}, by Diogo A. Gomes, Michele Ricciardi and "
                      r"Melih Ucer (2020).", tex)

    def test_paper_chapter_without_an_entry_has_no_byline(self):
        tex, _ = self.status_edition()
        self.assertNotIn(", by ", tex)

    def test_paper_chapter_prints_in_the_papers_order(self):
        _, order = self.status_edition()
        self.assertEqual(order[-3:], ["Def", "Zeta", "Alpha"])

    def test_a_dash_in_a_heading_is_a_tex_ligature(self):
        # amsbook capitalizes running heads, which breaks a UTF-8 dash under pdflatex.
        self.assertEqual(book.heading("Transport and Fokker\u2013Planck equations"),
                         "Transport and Fokker--Planck equations")
        self.assertEqual(book.heading("Sets \u2014 and *maps*"), r"Sets --- and \emph{maps}")

    def test_other_parts_are_unchanged(self):
        tex, order = self.status_edition(only={"Inner", "Apart"})
        self.assertEqual(order, ["Apart", "Inner"])
        self.assertIn(r"\chapter{Lp spaces}", tex)
        self.assertNotIn("Coverage", tex)
        self.assertNotIn(r"\bibliography", tex)

    FINDINGS = ('\n[[finding]]\nid = "P-BOREL"\nkind = "deviation"\nstatus = "open"\nwhere = "thm:a"\n'
                'summary = "Measurable is read as Borel, for $H$."\nevidence = "The note on regularity."\n'
                '\n[[finding]]\nid = "P-DIM"\nkind = "source-error"\nstatus = "open"\nwhere = "lemma_2"\n'
                'summary = "The proof uses $d > 2$."\nevidence = "Line 40."\n'
                'convention_check = "No standing assumption on $d$."\n')

    def with_findings(self, slug="Paper2020", text=PAPER):
        (self.root / f"paper_registry/{slug}.toml").write_text(text + self.FINDINGS, encoding="utf-8")

    def test_the_status_edition_prints_a_papers_errata_and_deviations(self):
        self.with_findings()
        tex, _ = self.status_edition()
        self.assertIn(r"\section*{Errata and deviations}", tex)
        self.assertIn(r"\textbf{P-BOREL.} Deviation in this formalization, open, awaiting the author's "
                      r"judgement. Where: thm:a.", tex)
        self.assertIn("Possible error in the source", tex)
        self.assertIn(r"lemma\_\allowbreak{}2", tex)
        self.assertIn(r"\textit{Conventions checked.} No standing assumption on $d$.", tex)
        self.assertLess(tex.index(r"\input{Papers/Paper2020/Alpha}"), tex.index("Errata and deviations"))

    def test_the_book_of_results_never_prints_them(self):
        self.with_findings()
        self.with_findings("Other2021", 'slug = "Other2021"\ntitle = "Another paper"\n')
        context = {"commit": "abc", "mathlib": "def", "time": "now"}
        tex, _ = book.document(self.root, self.records, self.notes, {}, "book", context)
        self.assertNotIn("Errata", tex)
        self.assertNotIn("P-BOREL", tex)
        self.assertNotIn("Another paper", tex)

    def test_a_paper_with_findings_and_no_results_gets_a_chapter(self):
        self.with_findings("Other2021", 'slug = "Other2021"\ntitle = "Another paper"\n')
        tex, order = self.status_edition()
        self.assertIn(r"\chapter{Another paper}", tex)
        self.assertEqual(tex.count("Errata and deviations"), 1)
        self.assertNotIn("Other2021", "".join(order))

    def test_a_single_result_or_another_chapter_doesnt_print_them(self):
        self.with_findings()
        self.assertNotIn("Errata", self.status_edition(only={"Alpha"}, errata=False)[0])
        self.assertNotIn("Errata", self.status_edition(only={"Inner", "Apart"})[0])

    def test_a_paper_with_no_record_still_prints_and_says_what_it_lacks(self):
        (self.root / "paper_registry/Paper2020.toml").unlink()
        tex, _ = self.status_edition()
        self.assertIn(r"\chapter{Paper2020}", tex)
        self.assertIn("Source version: not recorded.", tex)
        self.assertIn("no inventory", tex)


if __name__ == "__main__":
    unittest.main()
