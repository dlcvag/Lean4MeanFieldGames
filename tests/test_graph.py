"""Tests of the notes' dependency graph and the proposed chapter order."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import book  # noqa: E402
import graph  # noqa: E402


def note(id, type="theorem", lean=None, links=(), chapter="Lp", library="AnalysisBase"):
    return SimpleNamespace(id=id, type=type, title=id.replace("-", " "), lean=lean or [],
                           links=list(links), library=library, chapter=chapter,
                           front={"summary": ""})


def edge(a, b, kind="proof"):
    return {"from": a, "to": b, "kind": kind}


class EdgeTests(unittest.TestCase):
    def test_kinds_and_strongest_kind_wins(self):
        notes = {n.id: n for n in [
            note("D", "definition", ["d"]),
            note("E", "definition", ["e"]),
            note("A", lean=["a"], links=["D", "B"]),
            note("B", lean=["b"]),
        ]}
        decls = {
            "a": {"local_closure": [{"name": "d"}, {"name": "e"}], "proof_uses": ["b", "x"]},
            "b": {"proof_uses": []},
        }
        deps = {"A": {"D"}}
        edges = {(e["from"], e["to"]): e["kind"] for e in graph.edges_of(notes, decls, deps)}
        self.assertEqual(edges, {("A", "D"): "statement", ("A", "E"): "reads",
                                 ("A", "B"): "proof"})

    def test_a_proof_reaching_a_note_through_helpers_uses_it(self):
        notes = {n.id: n for n in [note("A", lean=["a"]), note("B", lean=["b"])]}
        decls = {"a": {"proof_uses": ["helper"], "proof_helpers": ["helper"],
                       "proof_reaches": ["b"]}}
        self.assertEqual(graph.edges_of(notes, decls, {}), [edge("A", "B")])

    def test_a_proof_using_a_restated_mathlib_theorem_uses_its_note(self):
        restated = note("Holder", lean=["ours.holder"])
        restated.front["restates_mathlib"] = "Mathlib.holder"
        notes = {"A": note("A", lean=["a"]), "Holder": restated}
        decls = {"a": {"proof_uses": ["Mathlib.holder"]}}
        self.assertEqual(graph.edges_of(notes, decls, {}), [edge("A", "Holder")])

    def test_a_statement_uses_the_note_of_an_upstream_declaration_but_not_notation(self):
        notes = {n.id: n for n in [note("A", lean=["a"]),
                                   note("Mathlib-Mem-Lp", "definition", ["MemLp"]),
                                   note("Notation", "definition", ["Real"], chapter="Notation")]}
        decls = {"a": {"upstream": [{"name": "MemLp"}, {"name": "Real"}, {"name": "Set"}]}}
        self.assertEqual(graph.edges_of(notes, decls, {}),
                         [edge("A", "Mathlib-Mem-Lp", "statement")])

    def test_link_to_a_missing_note_and_self_use_are_ignored(self):
        notes = {"A": note("A", lean=["a"], links=["Gone", "A"])}
        decls = {"a": {"proof_uses": ["a"]}}
        self.assertEqual(graph.edges_of(notes, decls, {}), [])


class ProposalTests(unittest.TestCase):
    def order(self, sections):
        return [n for s in sections for n in s["notes"]]

    def test_lemmas_come_just_before_their_theorem(self):
        notes = {n.id: n for n in [note("Big"), note("Big-Lemma"), note("Small"),
                                   note("Small-Lemma"), note("Shared")]}
        edges = [edge("Big", "Big-Lemma"), edge("Small", "Small-Lemma"),
                 edge("Big", "Shared"), edge("Small", "Shared")]
        sections = graph.propose_chapter(sorted(notes), notes, edges)
        self.assertEqual(sections[0]["title"], "Preliminaries")
        self.assertEqual(sections[0]["notes"], ["Shared"])
        self.assertEqual([s["anchor"] for s in sections[1:]], ["Big", "Small"])
        self.assertEqual(self.order(sections), ["Shared", "Big-Lemma", "Big", "Small-Lemma",
                                                "Small"])
        self.assertEqual(graph.violations(self.order(sections), edges), 0)

    def test_preliminaries_are_closed_under_use(self):
        # Only a definition no theorem uses needs X, and X needs Y, which one theorem needs too.
        notes = {n.id: n for n in [note("Def", "definition"), note("X"), note("Y"),
                                   note("T"), note("T-Lemma")]}
        edges = [edge("Def", "X", "statement"), edge("X", "Y"), edge("T", "Y"),
                 edge("T", "T-Lemma")]
        sections = graph.propose_chapter(sorted(notes), notes, edges)
        order = self.order(sections)
        self.assertEqual(sorted(order), sorted(notes))
        self.assertEqual(graph.violations(order, edges), 0)
        self.assertIn("Y", sections[0]["notes"])

    def test_loose_results_group_by_module(self):
        notes = {n.id: n for n in [note("P"), note("Q"), note("R")]}
        modules = {"P": "AnalysisBase.Lp.Clarkson", "Q": "AnalysisBase.Lp.Clarkson",
                   "R": "AnalysisBase.Lp.Other"}
        sections = graph.propose_chapter(sorted(notes), notes, [], modules)
        self.assertEqual([s["title"] for s in sections],
                         ["Further results: Clarkson", "Other results"])
        self.assertEqual(sections[1]["notes"], ["R"])

    def test_a_cycle_is_broken_and_every_note_placed(self):
        notes = {n.id: n for n in [note("A"), note("B"), note("C")]}
        edges = [edge("A", "B"), edge("B", "A"), edge("C", "A")]
        order = self.order(graph.propose_chapter(sorted(notes), notes, edges))
        self.assertEqual(sorted(order), ["A", "B", "C"])
        self.assertEqual(order[-1], "C")

    def test_link_edges_dont_order(self):
        notes = {n.id: n for n in [note("A"), note("B")]}
        edges = [edge("A", "B", "link")]
        self.assertEqual(graph.violations(["A", "B"], edges), 0)
        self.assertEqual(graph.violations(["A", "B"], [edge("A", "B")]), 1)


class CuratedSectionTests(unittest.TestCase):
    def test_file_names_go_both_ways(self):
        for module, chapter, key in (
                ("AnalysisBase.Lp.Clarkson", "Lp", "Clarkson"),
                ("AnalysisBase.Spec.Lp.Approximate", "Lp", "Spec.Approximate"),
                ("AnalysisBase.Interface.Lp", "Lp", "Interface"),
                ("AnalysisBase.Interface.Lp.Weak", "Lp", "Interface.Weak"),
                ("AnalysisBase.Lp.Deep.Down", "Lp", "Deep.Down")):
            self.assertEqual(graph.file_key(module, "AnalysisBase", chapter), key)
            self.assertEqual(graph.module_of(key, "AnalysisBase", chapter), module)
        self.assertEqual(graph.module_of("Spec.Approximate", "AnalysisBase", "Lp"),
                         "AnalysisBase.Spec.Lp.Approximate")
        self.assertEqual(graph.file_key("MFG.Systems.Basic", "AnalysisBase", "Lp"),
                         "MFG.Systems.Basic")

    def make(self, root, listing, files):
        (root / "book" / "AnalysisBase" / "Lp").mkdir(parents=True)
        (root / "book" / "AnalysisBase" / "Lp" / "sections.toml").write_text(listing)
        for f in files:
            path = root / "lean" / "AnalysisBase" / "Lp" / f"{f}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("")

    def test_sections_follow_the_list_and_the_graph_orders_inside(self):
        notes = {n.id: n for n in [note("A"), note("A-Lemma"), note("B"), note("Loose")]}
        modules = {"A": "AnalysisBase.Lp.Two", "A-Lemma": "AnalysisBase.Lp.Two",
                   "B": "AnalysisBase.Lp.One", "Loose": "AnalysisBase.Lp.Three"}
        edges = [edge("A", "A-Lemma"), edge("B", "A")]
        listing = ('[[section]]\ntitle = "First"\nfiles = ["Two"]\n'
                   '[[section]]\ntitle = "Second"\nfiles = ["One", "Gone", "Two"]\n')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.make(root, listing, ["One", "Two", "Three"])
            sections, problems = graph.curated_sections(root, "AnalysisBase", "Lp", sorted(notes),
                                                        notes, edges, modules)
        self.assertEqual([(s["title"], s["notes"]) for s in sections],
                         [("First", ["A-Lemma", "A"]), ("Second", ["B"]),
                          ("Other results", ["Loose"])])
        self.assertEqual(problems, ["Gone names no Lean file (lean/AnalysisBase/Lp/Gone.lean)",
                                    "Two is listed in two sections",
                                    "Three has notes and no section"])
        self.assertEqual(graph.section_uses(sections, edges), [])
        self.assertEqual(graph.section_uses(sections[::-1], edges), [edge("B", "A")])

    def test_an_upstream_note_goes_into_the_first_section_that_uses_it(self):
        def upstream(id):
            n = note(id, "definition")
            n.front["upstream"] = "Mathlib"
            return n
        notes = {n.id: n for n in [note("A"), note("B"), upstream("Up"), upstream("Under"),
                                   upstream("Unused")]}
        modules = {"A": "AnalysisBase.Lp.One", "B": "AnalysisBase.Lp.Two",
                   "Up": "Mathlib.X", "Under": "Mathlib.Y", "Unused": "Mathlib.Z"}
        edges = [edge("B", "Up", "statement"), edge("A", "B"), edge("Up", "Under", "statement")]
        listing = ('[[section]]\ntitle = "First"\nfiles = ["One"]\n'
                   '[[section]]\ntitle = "Second"\nfiles = ["Two"]\n')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.make(root, listing, ["One", "Two"])
            sections, problems = graph.curated_sections(root, "AnalysisBase", "Lp", sorted(notes),
                                                        notes, edges, modules)
        self.assertEqual(problems, [])
        self.assertEqual([(s["title"], s["notes"]) for s in sections],
                         [("First", ["Unused", "A"]), ("Second", ["Under", "Up", "B"])])

    def test_a_section_can_take_single_notes_from_another_file(self):
        notes = {n.id: n for n in [note("Cell"), note("Cyl"), note("Tor")]}
        modules = {"Cell": "AnalysisBase.Lp.CylinderGreen", "Cyl": "AnalysisBase.Lp.CylinderGreen",
                   "Tor": "AnalysisBase.Lp.Torus"}
        listing = ('[[section]]\ntitle = "Torus"\nfiles = ["Torus"]\nnotes = ["Cell", "Gone"]\n'
                   '[[section]]\ntitle = "Cylinder"\nfiles = ["CylinderGreen"]\n'
                   'notes = ["Cell"]\n')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.make(root, listing, ["CylinderGreen", "Torus"])
            sections, problems = graph.curated_sections(root, "AnalysisBase", "Lp", sorted(notes),
                                                        notes, [edge("Cyl", "Cell")], modules)
        self.assertEqual([(s["title"], s["notes"]) for s in sections],
                         [("Torus", ["Cell", "Tor"]), ("Cylinder", ["Cyl"])])
        self.assertEqual(problems, ["note Gone isn't in the chapter",
                                    "note Cell is named in two sections"])

    def test_a_chapter_with_no_list_has_one_untitled_section(self):
        notes = {n.id: n for n in [note("A"), note("B")]}
        with tempfile.TemporaryDirectory() as tmp:
            sections, problems = graph.curated_sections(Path(tmp), "AnalysisBase", "Lp",
                                                        sorted(notes), notes, [edge("A", "B")], {})
        self.assertEqual(problems, [])
        self.assertEqual([(s["title"], s["notes"]) for s in sections], [(None, ["B", "A"])])


class BookSectionTests(unittest.TestCase):
    def test_sections_keep_their_order_and_drop_what_isnt_printed(self):
        sections = [{"title": "Preliminaries", "notes": ["P", "Q"]},
                    {"title": "Big", "notes": ["L", "Big"]},
                    {"title": "Gone", "notes": ["Unprinted"]}]
        ordered, starts = book.sectioned(["Big", "L", "Q", "Stray"], sections)
        self.assertEqual(ordered, ["Q", "L", "Big", "Stray"])
        self.assertEqual(starts, {"Q": "Preliminaries", "L": "Big"})

    def test_an_untitled_section_prints_no_heading(self):
        ordered, starts = book.sectioned(["B", "A"], [{"title": None, "notes": ["A", "B"]}])
        self.assertEqual((ordered, starts), (["A", "B"], {}))

    def test_section_titles_avoid_letters_running_heads_break(self):
        self.assertEqual(book.section_heading("Structure of H¹(I), Poincaré–Wirtinger"),
                         r"Structure of H\textsuperscript{1}(I), Poincar\'{e}--Wirtinger")


class WriteTests(unittest.TestCase):
    def test_page_carries_the_data_and_cant_be_closed_early(self):
        data = {"nodes": [{"id": "X", "title": "</script> here"}], "edges": [], "chapters": [],
                "backward": []}
        with tempfile.TemporaryDirectory() as tmp:
            graph.write(data, Path(tmp))
            page = (Path(tmp) / "graph.html").read_text(encoding="utf-8")
            self.assertNotIn("/*GRAPH_DATA*/null", page)
            self.assertNotIn("</script> here", page)
            self.assertEqual(json.loads((Path(tmp) / "graph.json").read_text())["nodes"][0]["id"],
                             "X")


if __name__ == "__main__":
    unittest.main()
