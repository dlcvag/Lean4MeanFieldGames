"""Tests of notes' references: their form, their checks and their anchors."""
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import references  # noqa: E402

SECTION = """Free text before the entries is allowed.

- [@brezis2011, Theorem 4.1, p. 90] generalized: no $\\sigma$-finiteness,
  which Brezis assumes. Anchor: "monotone convergence theorem, Beppo Levi".
- [@folland1999, Theorem 6.19(a), pp. 194-195] exact:
"""


def note(section=SECTION, sources=("brezis2011", "folland1999"), tags=()):
    return SimpleNamespace(id="T", sections={"References": section},
                           front={"sources": list(sources), "tags": list(tags)})


class EntryTests(unittest.TestCase):
    def test_entries_are_read_with_their_parts(self):
        first, second = references.entries(SECTION)
        self.assertEqual(first["key"], "brezis2011")
        self.assertEqual(first["locus"], "Theorem 4.1, p. 90")
        self.assertEqual(first["pages"], [90, 90])
        self.assertEqual(first["relation"], "generalized")
        self.assertEqual(first["deviations"], "no $\\sigma$-finiteness, which Brezis assumes.")
        self.assertEqual(first["anchor"], "monotone convergence theorem, Beppo Levi")
        self.assertEqual(second["pages"], [194, 195])
        self.assertEqual((second["relation"], second["deviations"]), ("exact", ""))
        self.assertEqual(references.problems(note(), {"brezis2011", "folland1999"}), [])

    def test_a_malformed_entry_is_a_problem(self):
        section = ("- [@brezis2011, Theorem 4.1] restricted:\n"
                   "- [@nobody, Lemma 2, p. 3] similar: text\n"
                   "- [@folland1999, p. 4] variant: text\n"
                   "- see Brezis\n")
        self.assertEqual(references.problems(note(section), {"brezis2011", "folland1999"}), [
            "reference 1 (brezis2011) has no printed page at the end of its locus, such as "
            "`p. 90`",
            "reference 1 (brezis2011) is restricted but names no deviation",
            "reference 2 (nobody) has the relation 'similar', not one of exact, restricted, "
            "generalized, variant",
            "reference 2 (nobody) isn't in the bibliography",
            "reference 4 isn't an entry: `- [@key, locus] relation: deviations`"])

    def test_a_locus_may_not_hold_math_or_tex(self):
        for locus in ("remark after the definition of weak $L^p$, p. 198",
                      "Theorem 4.1 \\S2, p. 90"):
            section = f"- [@brezis2011, {locus}] variant: text\n"
            self.assertEqual(references.problems(note(section), {"brezis2011"}), [
                "reference 1 (brezis2011) has math or TeX in its locus, which the book's "
                "`\\cite[...]` can't take: write it in words, such as `weak Lp`"])

    def test_a_key_must_also_be_a_source(self):
        self.assertEqual(references.problems(note(sources=["brezis2011"]),
                                             {"brezis2011", "folland1999"}),
                         ["reference 2 (folland1999) isn't in the note's sources"])

    def test_a_project_lemma_may_cite_only_a_variant(self):
        problems = references.problems(note(tags=["project-lemma"]), {"brezis2011", "folland1999"})
        self.assertEqual(len(problems), 2)
        self.assertIn("only `variant` may be cited", problems[0])
        varied = SECTION.replace("generalized:", "variant:").replace("exact:", "variant: x")
        self.assertEqual(references.problems(note(varied, tags=["project-lemma"]),
                                             {"brezis2011", "folland1999"}), [])

    def test_a_note_without_the_section_has_nothing_to_check(self):
        self.assertEqual(references.problems(SimpleNamespace(sections={}, front={}), set()), [])

    def test_the_citation_names_each_locus(self):
        self.assertEqual(references.citation_locus(note()),
                         {"brezis2011": "Theorem 4.1, p. 90",
                          "folland1999": "Theorem 6.19(a), pp. 194-195"})
        self.assertEqual(references.short_name({"key": "k"}, {"author": "Brezis, H.",
                                                              "year": "2011"}), "Brezis (2011)")
        self.assertEqual(references.short_name({"key": "k"},
                                               {"author": "Evans, L. C. and Gariepy, R. F.",
                                                "year": "2015"}), "Evans and Gariepy (2015)")


class AnchorTests(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.literature = Path(self.dir.name)
        (self.literature / "scan.txt").write_text(
            "=== PDF page 102 ===\nTheorem 4.1 (monotone con-\nvergence theorem, Beppo\n"
            "Levi). Let\n=== PDF page 103 ===\nLemma 4.1 (Fatou’s lemma).\n",
            encoding="utf-8")
        self.held = {"brezis2011": {"file": "scan.pdf", "text": "scan.txt", "page_offset": 12}}

    def tearDown(self):
        self.dir.cleanup()

    def entry(self, anchor, pages=(90, 90)):
        return {"key": "brezis2011", "anchor": anchor, "pages": list(pages)}

    def test_an_anchor_is_found_on_its_page_across_breaks_and_hyphens(self):
        self.assertEqual(references.check_anchor(
            self.entry("Monotone convergence theorem, Beppo Levi"), self.literature, self.held),
            ("verified", ""))
        self.assertEqual(references.check_anchor(
            self.entry("Fatou's lemma", (91, 91)), self.literature, self.held),
            ("verified", ""))

    def test_an_anchor_on_another_page_is_not_found(self):
        self.assertEqual(references.check_anchor(self.entry("Fatou's lemma"), self.literature,
                                                 self.held),
                         ("not found", "the anchor isn't printed on p. 90"))
        self.assertEqual(references.check_anchor(self.entry("Fatou's lemma", (90, 91)),
                                                 self.literature, self.held), ("verified", ""))

    def test_what_cannot_be_checked_here_is_unchecked(self):
        self.assertEqual(references.check_anchor(self.entry(None), self.literature, self.held)[0],
                         "unchecked")
        self.assertEqual(references.check_anchor(self.entry("x"), self.literature, {}),
                         ("unchecked", "the text isn't listed in bibliography/holdings.toml"))
        gone = {"brezis2011": {"file": "gone.pdf", "text": "gone.txt"}}
        self.assertEqual(references.check_anchor(self.entry("x"), self.literature, gone),
                         ("unchecked", "the text isn't in literature/ here"))


    def test_a_text_in_volumes_is_read_from_the_volume_its_locus_names(self):
        volumes = {"brezis2011": {"volumes": {"I": {"file": "x.pdf", "text": "gone.txt"},
                                              "II": self.held["brezis2011"]}}}
        entry = dict(self.entry("Fatou's lemma", (91, 91)), locus="Vol. II, Lemma 4.1, p. 91")
        self.assertEqual(references.check_anchor(entry, self.literature, volumes),
                         ("verified", ""))
        entry["locus"] = "Vol. I, Lemma 4.1, p. 91"
        self.assertEqual(references.check_anchor(entry, self.literature, volumes),
                         ("unchecked", "the text isn't in literature/ here"))
        entry["locus"] = "Lemma 4.1, p. 91"
        self.assertEqual(references.check_anchor(entry, self.literature, volumes)[0], "unchecked")


if __name__ == "__main__":
    unittest.main()
