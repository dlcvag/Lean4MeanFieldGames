"""Tests of tools/mfg.py's Stage 0 checks. Run with: python3 -m unittest discover -s tests"""
import hashlib
import shutil
import sys
import tempfile
import contextlib
import io
import json
import unittest
import unittest.mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import mfg  # noqa: E402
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
id = "IB"
title = "PDE"
library = "PDEBase"

[[part]]
id = "II"
title = "MFG"
library = "MFG"

[[part]]
id = "III"
title = "Papers"
library = "Papers"
"""


class Project(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for tree in mfg.TREES:
            for library in ("AnalysisBase", "PDEBase", "MFG", "Papers"):
                if library != "Papers" or tree in ("vault", "book"):  # A paper's Lean is in its package.
                    (self.root / tree / library).mkdir(parents=True)
        (self.root / "book" / "structure.toml").write_text(STRUCTURE, encoding="utf-8")

    def package(self, slug="Good2020", registered=True):
        """A paper's package as `mfg.py check` wants it, following a small library manifest."""
        (self.root / "lakefile.toml").write_text('name = "Lean4MFG"\n', encoding="utf-8")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
        (self.root / "lake-manifest.json").write_text(json.dumps({
            "version": "1.3.0", "packagesDir": ".lake/packages", "name": "Lean4MFG", "lakeDir": ".lake",
            "fixedToolchain": False,
            "packages": [{"name": "mathlib", "type": "git", "rev": "abc", "inherited": False}]}),
            encoding="utf-8")
        folder = self.root / "examples" / slug
        (folder / "lean" / "Papers" / slug).mkdir(parents=True)
        (folder / "lakefile.toml").write_text(
            f'name = "{slug}"\npackagesDir = "../../.lake/packages"\n'
            f'[[require]]\nname = "Lean4MFG"\npath = "../.."\n', encoding="utf-8")
        (folder / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
        (folder / "lake-manifest.json").write_text(project.package_manifest_text(self.root, slug),
                                                   encoding="utf-8")
        if registered:
            (self.root / "paper_registry").mkdir(exist_ok=True)
            (self.root / "paper_registry" / f"{slug}.toml").write_text(f'slug = "{slug}"\n', encoding="utf-8")
        return folder


class StructureTests(Project):
    def test_empty_project_passes(self):
        self.assertEqual(mfg.structure_problems(self.root), [])

    def test_known_chapter_passes(self):
        (self.root / "vault" / "AnalysisBase" / "Lp").mkdir()
        self.assertEqual(mfg.structure_problems(self.root), [])

    def test_unknown_chapter_fails(self):
        (self.root / "Challenges" / "AnalysisBase" / "Nonsense").mkdir()
        self.assertEqual(len(mfg.structure_problems(self.root)), 1)

    def test_spec_and_interface_allowed_only_in_lean(self):
        (self.root / "lean" / "AnalysisBase" / "Spec").mkdir()
        (self.root / "lean" / "AnalysisBase" / "Interface").mkdir()
        self.assertEqual(mfg.structure_problems(self.root), [])
        (self.root / "vault" / "AnalysisBase" / "Spec").mkdir()
        self.assertEqual(len(mfg.structure_problems(self.root)), 1)

    def test_valid_slug_passes(self):
        (self.root / "vault" / "Papers" / "FerreiraGomesUcer2025").mkdir()
        self.assertEqual(mfg.structure_problems(self.root), [])

    def test_citekey_style_folders_fail(self):
        for bad in ("doi:10.1137", "Foo-Bar", "lowercase2025", "a.b"):
            (self.root / "vault" / "Papers" / bad).mkdir()
            (self.root / "examples" / bad).mkdir(parents=True)
        self.assertEqual(len(mfg.structure_problems(self.root)), 8)

    def test_a_papers_lean_is_never_in_the_librarys_trees(self):
        (self.root / "lean" / "Papers" / "Good2020").mkdir(parents=True)
        self.assertIn("examples/<Slug>/lean/Papers/<Slug>/", mfg.structure_problems(self.root)[0])


class PackageTests(Project):
    """Each paper is its own package, tied to the library and to the library's pins."""

    def problems(self):
        return mfg.package_problems(self.root)

    def test_a_well_formed_package_passes(self):
        self.package()
        self.assertEqual(self.problems(), [])

    def test_a_folder_without_a_lake_file_isnt_a_package(self):
        (self.root / "examples" / "Good2020").mkdir(parents=True)
        self.assertIn("no lakefile.toml", self.problems()[0])

    def test_a_package_needs_a_registry_record(self):
        self.package(registered=False)
        self.assertIn("no record in paper_registry/", self.problems()[0])

    def test_modules_stay_under_the_papers_own_name(self):
        folder = self.package()
        (folder / "lean" / "Papers" / "Other2021").mkdir()
        (folder / "lean" / "Papers" / "Other2021" / "A.lean").write_text("", encoding="utf-8")
        self.assertIn("isn't under lean/Papers/Good2020/", self.problems()[0])

    def test_a_package_requires_the_library_and_nothing_else(self):
        folder = self.package()
        with (folder / "lakefile.toml").open("a", encoding="utf-8") as file:
            file.write('[[require]]\nname = "other"\ngit = "https://example.com/other"\n')
        self.assertIn("nothing else", self.problems()[0])

    def test_a_package_uses_the_librarys_packages(self):
        folder = self.package()
        text = (folder / "lakefile.toml").read_text(encoding="utf-8")
        (folder / "lakefile.toml").write_text(text.replace("../../.lake/packages", ".lake/packages"),
                                              encoding="utf-8")
        self.assertIn("packagesDir", self.problems()[0])

    def test_a_manifest_that_drifts_from_the_librarys_pins_is_caught_and_synced(self):
        folder = self.package()
        manifest = json.loads((self.root / "lake-manifest.json").read_text(encoding="utf-8"))
        manifest["packages"][0]["rev"] = "def"
        (self.root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        found = self.problems()
        self.assertTrue(any("lean-toolchain" in p for p in found))
        self.assertTrue(any("sync-packages" in p for p in found))
        with contextlib.redirect_stdout(io.StringIO()):
            mfg.sync_packages(self.root)
        self.assertEqual(self.problems(), [])
        pinned = json.loads((folder / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
        self.assertEqual([(p["name"], p.get("rev"), p["inherited"]) for p in pinned],
                         [("Lean4MFG", None, False), ("mathlib", "def", True)])

    def test_the_checkers_view_joins_the_library_and_every_paper(self):
        library = self.root / ".lake/build/lib/lean"
        (library / "Challenges/AnalysisBase").mkdir(parents=True)
        (library / "Challenges/Papers/Old2019").mkdir(parents=True)  # From before papers had packages.
        (library / "Challenges.olean").write_text("", encoding="utf-8")
        for slug in ("Good2020", "Next2021"):
            built = self.package(slug) / ".lake/build/lib/lean"
            (built / "Papers" / slug).mkdir(parents=True)
            (built / "Challenges/Papers" / slug).mkdir(parents=True)
        view = mfg.compiled_view(self.root)
        found = sorted(p.relative_to(view).as_posix() for p in view.rglob("*") if p.is_symlink())
        self.assertEqual(found, ["Challenges.olean", "Challenges/AnalysisBase", "Challenges/Papers/Good2020",
                                 "Challenges/Papers/Next2021", "Papers/Good2020", "Papers/Next2021"])
        self.assertEqual((view / "Papers/Next2021").resolve(),
                         (self.root / "examples/Next2021/.lake/build/lib/lean/Papers/Next2021").resolve())
        shutil.rmtree(self.root / "examples/Next2021")
        mfg.compiled_view(self.root)
        self.assertFalse((view / "Papers/Next2021").is_symlink(), "a paper that's gone leaves the view")
        self.assertTrue((view / "Papers/Good2020").is_symlink())

    def test_the_map_finds_a_papers_modules_in_its_package(self):
        folder = self.package()
        (folder / "lean/Papers/Good2020/Main.lean").write_text("", encoding="utf-8")
        (folder / "Challenges/Papers/Good2020").mkdir(parents=True)
        (folder / "Challenges/Papers/Good2020/Main.lean").write_text("", encoding="utf-8")
        (folder / "Challenges/Papers/Good2020/Main.json").write_text(
            '{"challenge_module": "Challenges.Papers.Good2020.Main", "solution_module": "Papers.Good2020.Main"}',
            encoding="utf-8")
        (self.root / "lean/AnalysisBase/A.lean").write_text("", encoding="utf-8")
        self.assertEqual(project.module_path(self.root, "Papers.Good2020.Main"),
                         folder / "lean/Papers/Good2020/Main.lean")
        self.assertEqual(project.module_path(self.root, "Challenges.Papers.Good2020.Main"),
                         folder / "Challenges/Papers/Good2020/Main.lean")
        self.assertEqual(project.module_path(self.root, "AnalysisBase.A"), self.root / "lean/AnalysisBase/A.lean")
        self.assertEqual(project.lean_modules(self.root, "lean"), ["AnalysisBase.A", "Papers.Good2020.Main"])
        self.assertEqual(project.lean_modules(self.root, "Challenges"), ["Challenges.Papers.Good2020.Main"])
        self.assertIn("Challenges.Papers.Good2020.Main", project.load_challenges(self.root))
        self.assertEqual(mfg.packet_modules({"allowed_paths": [
            "examples/Good2020/lean/Papers/Good2020/Main.lean", "lean/AnalysisBase/A.lean"]}),
            ["Papers.Good2020.Main", "AnalysisBase.A"])

    def test_missing_part_folder_fails(self):
        (self.root / "book" / "PDEBase").rmdir()
        self.assertEqual(mfg.structure_problems(self.root), ["missing book/PDEBase/"])


RECORD = """slug = "Good2020"
kind = "paper"
citekey = "known2020"
title = "A good paper"
arxiv = ""
source_file = ""
source_sha256 = ""
reading_note = ""
inventory_reviewed_at_sha = ""
status = "candidate"
"""


class RegistryTests(Project):
    def setUp(self):
        super().setUp()
        (self.root / "paper_registry").mkdir()
        (self.root / "bibliography").mkdir()
        (self.root / "bibliography/mfgv10_nn.bib").write_text("@book{known2020,\n}\n", encoding="utf-8")
        (self.root / "bibliography/proposed.bib").write_text("@book{proposed2020,\n}\n", encoding="utf-8")

    def record(self, text=RECORD, name="Good2020"):
        (self.root / "paper_registry" / f"{name}.toml").write_text(text, encoding="utf-8")

    def problems(self, text=RECORD, name="Good2020"):
        self.record(text, name)
        return mfg.registry_problems(self.root)

    def assert_one(self, problems, text):
        self.assertEqual(len(problems), 1, problems)
        self.assertIn(text, problems[0])

    def test_good_record_passes(self):
        self.assertEqual(self.problems(), [])

    def test_no_registry_passes(self):
        (self.root / "paper_registry").rmdir()
        self.assertEqual(mfg.registry_problems(self.root), [])

    def test_template_and_other_files_are_skipped(self):
        self.record('slug = ""\n', "_template")
        (self.root / "paper_registry/ROADMAP.md").write_text("x", encoding="utf-8")
        self.assertEqual(mfg.registry_problems(self.root), [])

    def test_invalid_toml_is_a_problem_and_not_a_crash(self):
        self.assert_one(self.problems("slug = \n"), "isn't valid TOML")

    def test_every_field_is_required(self):
        for field in mfg.REGISTRY_FIELDS:
            lines = [l for l in RECORD.splitlines() if not l.startswith(f"{field} =")]
            self.assertTrue(any(f"has no {field}" in p for p in self.problems("\n".join(lines) + "\n")), field)

    def test_core_fields_cant_be_empty(self):
        for field in ("kind", "citekey", "title", "status"):
            text = "\n".join(f'{field} = ""' if l.startswith(f"{field} =") else l for l in RECORD.splitlines())
            self.assertTrue(any(f"empty {field}" in p for p in self.problems(text + "\n")), field)

    def test_kind_must_be_paper_or_book(self):
        self.assert_one(self.problems(RECORD.replace('kind = "paper"', 'kind = "thesis"')), "thesis")
        self.assertEqual(self.problems(RECORD.replace('kind = "paper"', 'kind = "book"')), [])

    def test_status_must_be_known(self):
        self.assert_one(self.problems(RECORD.replace('"candidate"', '"finished"')), "finished")

    def test_slug_must_match_the_file_name(self):
        self.assert_one(self.problems(name="Other2020"), "the slug Good2020")

    def test_citekey_may_be_canonical_or_proposed_but_must_exist(self):
        self.assertEqual(self.problems(RECORD.replace("known2020", "proposed2020")), [])
        self.assert_one(self.problems(RECORD.replace("known2020", "invented2020")), "invented2020")

    def test_inventory_must_exist_if_named(self):
        text = RECORD + 'inventory_file = "paper_registry/inventory/Good2020.csv"\n'
        self.assert_one(self.problems(text), "names the inventory")
        (self.root / "paper_registry/inventory").mkdir()
        (self.root / "paper_registry/inventory/Good2020.csv").write_text("", encoding="utf-8")
        self.assertEqual(self.problems(text), [])

    def with_source(self, digest):
        return (RECORD.replace('source_file = ""', 'source_file = "literature/a.tex"')
                .replace('source_sha256 = ""', f'source_sha256 = "{digest}"'))

    def test_absent_source_passes_as_in_a_fresh_clone(self):
        self.assertEqual(self.problems(self.with_source("anything")), [])

    def test_present_source_must_match_its_hash(self):
        (self.root / "literature").mkdir()
        (self.root / "literature/a.tex").write_bytes(b"text")
        right = hashlib.sha256(b"text").hexdigest()
        self.assertEqual(self.problems(self.with_source(right)), [])
        self.assert_one(self.problems(self.with_source("0" * 64)), "doesn't match")

    def test_file_without_hash_or_hash_without_file_fails(self):
        text = RECORD.replace('source_file = ""', 'source_file = "literature/a.tex"')
        self.assert_one(self.problems(text), "both source_file and source_sha256")

    def test_inventory_entries_are_checked(self):
        entry = '\n[[theorem]]\nlabel = "thm:a"\nnote = "{}"\ncorrespondence = "{}"\n'
        self.assert_one(self.problems(RECORD + entry.format("", "similar")), "similar")
        self.assert_one(self.problems(RECORD + entry.format("Missing", "exact")), "missing note")
        (self.root / "vault/Papers/Good2020").mkdir()
        (self.root / "vault/Papers/Good2020/Found.md").write_text("", encoding="utf-8")
        self.assertEqual(self.problems(RECORD + entry.format("Found", "exact")), [])

    def test_a_paper_folder_needs_a_record(self):
        (self.root / "vault/Papers/Lost2020").mkdir()
        self.assert_one(self.problems(), "Lost2020")

    FINDING = ('\n[[finding]]\nid = "G-ONE"\nkind = "deviation"\nstatus = "open"\nwhere = "thm:main"\n'
               'summary = "Measurable is read as Borel."\nevidence = "The note on $H$."\n')

    def test_a_complete_finding_passes(self):
        self.assertEqual(self.problems(RECORD + self.FINDING), [])

    def test_every_finding_field_is_required(self):
        for field in mfg.FINDING_FIELDS:
            text = "\n".join(l for l in self.FINDING.splitlines() if not l.startswith(f"{field} ="))
            self.assertTrue(any(f"has no {field}" in p for p in self.problems(RECORD + text + "\n")), field)

    def test_kind_and_status_must_be_known(self):
        self.assert_one(self.problems(RECORD + self.FINDING.replace('"deviation"', '"typo"')), "typo")
        self.assert_one(self.problems(RECORD + self.FINDING.replace('"open"', '"fixed"')), "fixed")

    def test_a_source_error_needs_its_convention_check(self):
        error = self.FINDING.replace('"deviation"', '"source-error"')
        self.assert_one(self.problems(RECORD + error), "convention_check")
        checked = error + 'convention_check = "Sections 1 and 2 have no convention giving $d > 2$."\n'
        self.assertEqual(self.problems(RECORD + checked), [])

    def test_findings_need_distinct_identifiers_and_known_fields(self):
        self.assert_one(self.problems(RECORD + self.FINDING + self.FINDING), "used twice")
        self.assert_one(self.problems(RECORD + self.FINDING + 'severity = "high"\n'), "unknown fields")

    def test_finding_text_must_print(self):
        self.assert_one(self.problems(RECORD + self.FINDING.replace("Borel.", "`Borel`.")), "code or Lean")


class CaseCollisionTests(unittest.TestCase):
    def test_distinct_paths_pass(self):
        self.assertEqual(mfg.case_collisions(["lean/MFG.lean", "lean/MFG/A.lean"]), [])

    def test_directory_collision_found(self):
        found = mfg.case_collisions(["Papers/a.md", "papers/b.toml"])
        self.assertEqual(found, [("Papers", "papers")])

    def test_file_collision_found(self):
        self.assertEqual(len(mfg.case_collisions(["plan.md", "PLAN.md"])), 1)


class DependencyTests(unittest.TestCase):
    def check(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lakefile.toml").write_text(text, encoding="utf-8")
            return mfg.dependency_problems(Path(tmp))

    def test_mathlib_only_passes(self):
        self.assertEqual(self.check('[[require]]\nname = "mathlib"\n'), [])

    def test_extra_dependency_fails(self):
        text = '[[require]]\nname = "mathlib"\n[[require]]\nname = "brownian"\n'
        self.assertEqual(len(self.check(text)), 1)

    def test_tauceti_pinned_passes(self):
        text = ('[[require]]\nname = "mathlib"\n[[require]]\nname = "TauCeti"\n'
                'git = "https://github.com/TauCetiProject/TauCeti"\nrev = "v4.35.0"\n')
        self.assertEqual(self.check(text), [])

    def test_unpinned_dependency_fails(self):
        text = ('[[require]]\nname = "mathlib"\n[[require]]\nname = "TauCeti"\n'
                'git = "https://github.com/TauCetiProject/TauCeti"\n')
        self.assertEqual(len(self.check(text)), 1)

    def test_dependency_from_another_repository_fails(self):
        text = ('[[require]]\nname = "mathlib"\n[[require]]\nname = "TauCeti"\n'
                'git = "https://github.com/someone/TauCeti"\nrev = "v4.35.0"\n')
        self.assertEqual(len(self.check(text)), 1)

    def test_no_dependency_fails(self):
        self.assertEqual(len(self.check('name = "x"\n')), 1)


class EnsureStoreTests(Project):
    """A worktree with no packages is linked to the shared store before Lake runs in it."""

    def setUp(self):
        super().setUp()
        self.package()
        stores = Path(self.tmp.name + "-stores")
        self.store = stores / mfg.store_key(self.root)
        self.store.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, stores, True)
        patch = unittest.mock.patch.object(mfg, "STORE_ROOT", stores)
        patch.start()
        self.addCleanup(patch.stop)
        self.link = self.root / ".lake" / "packages"

    def quietly(self, folder):
        with contextlib.redirect_stderr(io.StringIO()) as said:
            mfg.ensure_store(folder)
        return said.getvalue()

    def test_a_checkout_with_no_packages_is_linked(self):
        self.assertIn("Linked", self.quietly(self.root))
        self.assertTrue(self.link.is_symlink())
        self.assertEqual(self.link.resolve(), self.store.resolve())
        self.assertEqual(self.quietly(self.root), "")

    def test_a_papers_package_links_the_checkout_above_it(self):
        self.quietly(self.root / "examples" / "Good2020")
        self.assertEqual(self.link.resolve(), self.store.resolve())
        self.assertFalse((self.root / "examples" / "Good2020" / ".lake" / "packages").exists())

    def test_a_private_copy_is_left_with_a_warning(self):
        (self.link / "mathlib").mkdir(parents=True)
        self.assertIn("private copy", self.quietly(self.root))
        self.assertFalse(self.link.is_symlink())
        self.assertTrue((self.link / "mathlib").is_dir())

    def test_nothing_is_made_without_a_store_or_a_manifest(self):
        self.store.rmdir()
        self.assertEqual(self.quietly(self.root), "")
        self.assertFalse(self.link.exists())
        other = self.root / "elsewhere"
        other.mkdir()
        self.assertEqual(self.quietly(other), "")
        self.assertFalse((other / ".lake").exists())

    def test_lake_is_never_run_before_the_link_is_made(self):
        seen = []

        def fake(args, **kwargs):
            seen.append(self.link.is_symlink())
            return mfg.subprocess.CompletedProcess(args, 0, "", "")

        with unittest.mock.patch.object(mfg.subprocess, "run", fake), \
                contextlib.redirect_stderr(io.StringIO()):
            mfg.run(self.root, "lake", "build")
        self.assertEqual(seen[-1], True)


if __name__ == "__main__":
    unittest.main()
