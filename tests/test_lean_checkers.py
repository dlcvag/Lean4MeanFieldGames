"""End-to-end tests of the Lean checkers, on small modules compiled in a temporary directory.

Each case gives a challenge and a solution, and says whether the check must pass. These fixtures
import no Mathlib, so they run quickly.
"""
import contextlib
import io
import json
import os
import sys
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
PATH = os.pathsep.join([str(Path.home() / ".elan" / "bin"), os.environ.get("PATH", "")])


def lean_path() -> str:
    env = dict(os.environ, PATH=PATH)
    subprocess.run(["lake", "build", "check_challenge", "check_axioms", "check_replay", "lean4mfg_export"], cwd=ROOT, env=env,
                   check=True, capture_output=True)
    out = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, env=env, check=True,
                         capture_output=True, text=True)
    return out.stdout.strip()


class CheckerCase(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean_path = lean_path()

    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)

    def compile(self, module: str, source: str) -> None:
        path = self.dir.joinpath(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding="utf-8")
        olean = path.with_suffix(".olean")
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        result = subprocess.run(["lean", "-R", str(self.dir), "-o", str(olean), str(path)], cwd=ROOT,
                                env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def config(self, name="c", targets=("Review.target",), axioms=None, challenge="Challenges.T",
               solution="AnalysisBase.T") -> Path:
        config = self.dir / f"{name}.json"
        config.write_text(json.dumps({
            "challenge_module": challenge, "solution_module": solution,
            "theorem_names": list(targets) if not isinstance(targets, str) else [targets],
            "permitted_axioms": axioms or ["propext", "Quot.sound", "Classical.choice"],
        }), encoding="utf-8")
        return config

    def run_checker(self, *args) -> subprocess.CompletedProcess:
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        return subprocess.run([str(ROOT / ".lake/build/bin/check_challenge"), *map(str, args)], cwd=ROOT,
                              env=env, capture_output=True, text=True)

    def check_many(self, *configs) -> dict[str, dict]:
        """Several configs in one process, as `mfg.py export` runs them: each one's reported outcome."""
        result = self.run_checker("--json", *configs)
        lines = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        self.assertEqual([line["config"] for line in lines], [str(c) for c in configs], result.stderr)
        self.assertEqual(result.returncode, 1 if any(line["code"] for line in lines) else 0)
        return {Path(line["config"]).stem: line for line in lines}

    def check(self, targets=("Review.target"), axioms=None, spec="") -> subprocess.CompletedProcess:
        """One config checked alone. Checked again in the form for several, which must agree exactly."""
        config = self.config(targets=targets, axioms=axioms)
        alone = self.run_checker(config)
        together = self.check_many(config)["c"]
        self.assertEqual((together["code"], together["out"], together["err"]),
                         (alone.returncode, alone.stdout.strip(), alone.stderr.strip()))
        return alone

    def pair(self, challenge: str, solution: str) -> None:
        self.compile("Challenges.T", challenge)
        self.compile("AnalysisBase.T", solution)

    def assert_rejected(self, result, text=""):
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(text, result.stderr)

    def test_matching_proof_passes(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "theorem Review.target : 1 = 1 := rfl\n")
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_compiled_solution_with_no_source_rejected(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "theorem Review.target : 1 = 1 := rfl\n")
        (self.dir / "AnalysisBase" / "T.lean").unlink()
        self.assert_rejected(self.check(), "has no source")

    def test_empty_inductive_against_inhabited_rejected(self):
        self.pair(
            "namespace Review\ninductive Target : Prop\ntheorem target : Target := by sorry\nend Review\n",
            "namespace Review\ninductive Target : Prop where\n  | intro : Target\n"
            "theorem target : Target := Target.intro\nend Review\n",
        )
        self.assert_rejected(self.check(), "differs")

    def test_added_constructor_rejected(self):
        self.pair(
            "namespace Review\ninductive T : Prop where\n  | a : T\ntheorem target : T := by sorry\nend Review\n",
            "namespace Review\ninductive T : Prop where\n  | a : T\n  | b : T\n"
            "theorem target : T := T.a\nend Review\n",
        )
        self.assert_rejected(self.check(), "differs")

    def test_changed_structure_field_rejected(self):
        self.pair(
            "namespace Review\nstructure S : Prop where\n  x : 1 = 1\ntheorem target : S := by sorry\nend Review\n",
            "namespace Review\nstructure S : Prop where\n  x : 2 = 2\n"
            "theorem target : S := ⟨rfl⟩\nend Review\n",
        )
        self.assert_rejected(self.check(), "differs")

    def test_extra_hypothesis_rejected(self):
        self.pair("theorem Review.target (n : Nat) : n = n := by sorry\n",
                  "theorem Review.target (n : Nat) (_h : n = 0) : n = n := rfl\n")
        self.assert_rejected(self.check(), "differs")

    def test_changed_definition_rejected(self):
        self.pair(
            "def Review.good : Prop := 1 = 2\ntheorem Review.target : Review.good := by sorry\n",
            "def Review.good : Prop := 1 = 1\ntheorem Review.target : Review.good := rfl\n",
        )
        self.assert_rejected(self.check(), "differs")

    def test_sorry_in_solution_rejected(self):
        self.pair("theorem Review.target : 1 = 2 := by sorry\n", "theorem Review.target : 1 = 2 := by sorry\n")
        self.assert_rejected(self.check(), "forbidden axioms")

    def test_smuggled_axiom_rejected(self):
        self.pair("theorem Review.target : 1 = 2 := by sorry\n",
                  "axiom Review.bad : 1 = 2\ntheorem Review.target : 1 = 2 := Review.bad\n")
        self.assert_rejected(self.check(), "forbidden axioms")

    def test_definition_in_place_of_theorem_rejected(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "def Review.target : 1 = 1 := rfl\n")
        self.assert_rejected(self.check(), "must be a theorem")

    def test_universe_order_is_reported(self):
        self.pair(
            "theorem Review.target.{u, v} (_ : Type u) (_ : Type v) : 1 = 1 := by sorry\n",
            "theorem Review.target.{v, u} (_ : Type u) (_ : Type v) : 1 = 1 := rfl\n",
        )
        self.assert_rejected(self.check(), "universe parameters")

    def test_generated_binder_names_are_accepted(self):
        # An unnamed instance binder's generated name contains the module's name.
        signature = "theorem Review.target {a : Type} [Inhabited a] (_named : a = a) : a = a :="
        self.pair(f"{signature} by sorry\n", f"{signature} rfl\n")
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_changed_binder_annotation_rejected(self):
        self.pair("theorem Review.target {n : Nat} : n = n := by sorry\n",
                  "theorem Review.target (n : Nat) : n = n := rfl\n")
        self.assert_rejected(self.check(), "differs")

    def export(self, module: str, name: str = "Review.target") -> dict:
        names = self.dir / "names"
        names.write_text(name + "\n", encoding="utf-8")
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        import mfg
        exported = self.dir / "export.json"
        with open(exported, "wb") as f:
            out = subprocess.run([str(ROOT / ".lake/build/bin/lean4mfg_export"), str(names), module],
                                 cwd=ROOT, env=env, stdout=f, stderr=subprocess.PIPE, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertTrue(mfg.export_complete(exported))
        return mfg.read_export(exported)["requested"][name]

    def test_exported_meaning_is_the_same_in_challenge_and_solution(self):
        # An unnamed instance binder's generated name contains the module's name.
        signature = "theorem Review.target {a : Type} [Inhabited a] (_named : a = a) : a = a :="
        self.pair(f"{signature} by sorry\n", f"{signature} rfl\n")
        challenge, solution = self.export("Challenges.T"), self.export("AnalysisBase.T")
        for field in ("statement", "level_params", "boundary"):
            self.assertEqual(challenge[field], solution[field], field)
        self.assertEqual(sorted([x["name"], x["data"]] for x in challenge["local_closure"]),
                         sorted([x["name"], x["data"]] for x in solution["local_closure"]))

    def closure_of(self, source: str) -> list:
        self.compile("AnalysisBase.T", source)
        return sorted([x["name"], x["data"]] for x in self.export("AnalysisBase.T")["local_closure"])

    def test_swapping_definition_bodies_is_seen_end_to_end(self):
        template = "def Review.P : Prop := {}\ndef Review.Q : Prop := {}\n" \
                   "theorem Review.target : Review.P ∨ Review.Q := by sorry\n"
        self.assertNotEqual(self.closure_of(template.format("True", "False")),
                            self.closure_of(template.format("False", "True")))

    def test_a_prop_with_no_arguments_in_a_closure_is_warned_of_end_to_end(self):
        import coherence
        import project
        self.compile("Challenges.T", "def Review.Hard : Prop := ∀ n : Nat, n = n\n"
                     "def Review.Shape (n : Nat) : Prop := n = n\n"
                     "theorem Review.target : Review.Hard → Review.Shape 1 := by sorry\n")
        decls = {"Review.target": self.export("Challenges.T")}
        note = project.Note("Target", Path("Target.md"), "AnalysisBase", "Lp", {"lean": ["Review.target"]})
        warnings = coherence.disguised_theorems({"Target": note}, decls)
        self.assertEqual(len(warnings), 1, warnings)
        self.assertIn("Review.Hard", warnings[0])

    def test_export_reports_what_a_proof_uses(self):
        self.compile("AnalysisBase.T", "theorem Review.target (a b : Nat) : a + b = b + a := Nat.add_comm a b\n")
        self.assertIn("Nat.add_comm", self.export("AnalysisBase.T")["proof_uses"])

    def test_exported_meaning_ignores_binder_names(self):
        self.compile("AnalysisBase.T", "theorem Review.target (n : Nat) : n = n := rfl\n")
        before = self.export("AnalysisBase.T")["statement"]
        self.compile("AnalysisBase.T", "theorem Review.target (k : Nat) : k = k := rfl\n")
        self.assertEqual(before, self.export("AnalysisBase.T")["statement"])

    def test_exported_meaning_sees_a_changed_statement(self):
        self.compile("AnalysisBase.T", "theorem Review.target (n : Nat) : n = n := rfl\n")
        before = self.export("AnalysisBase.T")["statement"]
        self.compile("AnalysisBase.T", "theorem Review.target (n : Nat) : n + 0 = n := rfl\n")
        self.assertNotEqual(before, self.export("AnalysisBase.T")["statement"])

    def refute(self, decl="Review.target_false", module="AnalysisBase.T") -> subprocess.CompletedProcess:
        config = self.dir / "c.json"
        config.write_text(json.dumps({
            "challenge_module": "Challenges.T", "solution_module": "AnalysisBase.T",
            "theorem_names": ["Review.target"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }), encoding="utf-8")
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        return subprocess.run([str(ROOT / ".lake/build/bin/check_challenge"), "--refutation", str(config),
                               "Review.target", decl, module], cwd=ROOT, env=env, capture_output=True, text=True)

    def test_whole_statement_refutation_passes(self):
        self.pair("theorem Review.target (n : Nat) : n = 0 := by sorry\n",
                  "theorem Review.target_false : ¬ ∀ (n : Nat), n = 0 := fun h => by\n"
                  "  have := h 1\n  omega\n")
        result = self.refute()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_pointwise_refutation_rejected(self):
        self.pair("theorem Review.target (n : Nat) : n = 0 := by sorry\n",
                  "theorem Review.target_false : ¬ (1 : Nat) = 0 := by omega\n")
        self.assertEqual(self.refute().returncode, 1)
        self.assertIn("whole statement", self.refute().stderr)

    def test_refuting_a_weakened_variant_rejected(self):
        self.pair("theorem Review.target (n : Nat) (_h : n = n) : n = 0 := by sorry\n",
                  "theorem Review.target_false : ¬ ∀ (n : Nat), n = 0 := fun h => by\n"
                  "  have := h 1\n  omega\n")
        self.assertIn("whole statement", self.refute().stderr)

    def test_universal_claim_refuted_at_level_zero(self):
        self.pair("theorem Review.target.{u} (a : Type u) (x y : a) : x = y := by sorry\n",
                  "theorem Review.target_false : ¬ ∀ (a : Type) (x y : a), x = y := fun h => by\n"
                  "  have := h Bool true false\n  simp at this\n")
        result = self.refute()
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_refutation_using_sorry_rejected(self):
        self.pair("theorem Review.target (n : Nat) : n = n := by sorry\n",
                  "theorem Review.target_false : ¬ ∀ (n : Nat), n = n := by sorry\n")
        self.assertIn("forbidden axioms", self.refute().stderr)

    def test_refutation_with_a_changed_definition_rejected(self):
        self.pair("def Review.bad : Prop := 1 = 1\ntheorem Review.target : Review.bad := by sorry\n",
                  "def Review.bad : Prop := 1 = 2\n"
                  "theorem Review.target_false : ¬ Review.bad := by\n  simp [Review.bad]\n")
        self.assertIn("differs", self.refute().stderr)

    def axioms(self, *modules) -> subprocess.CompletedProcess:
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        return subprocess.run([str(ROOT / ".lake/build/bin/check_axioms"), *modules], cwd=ROOT, env=env,
                              capture_output=True, text=True)

    def test_environment_check_passes_clean_code(self):
        self.compile("AnalysisBase.T", "theorem Review.ok : 1 = 1 := rfl\n")
        self.assertEqual(self.axioms("AnalysisBase.T").returncode, 0)

    def test_environment_check_finds_sorry_in_an_unimported_module(self):
        self.compile("AnalysisBase.Root", "theorem Review.ok : 1 = 1 := rfl\n")
        self.compile("AnalysisBase.Orphan", "theorem Review.bad : 1 = 2 := by sorry\n")
        result = self.axioms("AnalysisBase.Root", "AnalysisBase.Orphan")
        self.assertEqual(result.returncode, 1)
        self.assertIn("sorryAx", result.stderr)

    def test_environment_check_finds_a_smuggled_axiom(self):
        self.compile("AnalysisBase.T", "axiom Review.bad : 1 = 2\n")
        self.assertIn("Review.bad", self.axioms("AnalysisBase.T").stderr)

    def test_environment_check_finds_unsafe_code(self):
        self.compile("AnalysisBase.T", "unsafe def Review.bad : Nat := 1\n")
        self.assertIn("unsafe", self.axioms("AnalysisBase.T").stderr)

    def test_environment_check_finds_production_reaching_a_challenge(self):
        self.compile("Challenges.T", "theorem Review.t : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.T", "import Challenges.T\n")
        self.assertIn("reaches a challenge", self.axioms("AnalysisBase.T").stderr)

    def test_empty_target_list_rejected(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "theorem Review.target : 1 = 1 := rfl\n")
        self.assert_rejected(self.check(targets=[]), "theorem_names is empty")

    def test_duplicate_targets_rejected(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "theorem Review.target : 1 = 1 := rfl\n")
        self.assert_rejected(self.check(targets=["Review.target", "Review.target"]), "duplicates")

    def test_widening_axioms_rejected(self):
        self.pair("theorem Review.target : 1 = 1 := by sorry\n", "theorem Review.target : 1 = 1 := rfl\n")
        self.assert_rejected(self.check(axioms=["sorryAx"]), "may not include")

    def test_challenge_reaching_solution_rejected(self):
        self.compile("AnalysisBase.T", "theorem Review.other : 1 = 1 := rfl\n")
        self.compile("Challenges.T", "import AnalysisBase.T\ntheorem Review.target : 1 = 1 := by sorry\n")
        self.assert_rejected(self.check(), "reach")

    def test_solution_reaching_challenge_rejected(self):
        self.compile("Challenges.T", "theorem Review.target : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.T", "import Challenges.T\ntheorem Review.other : 1 = 1 := rfl\n")
        self.assert_rejected(self.check(), "reach a challenge")

    def assert_same_as_alone(self, together: dict, config: Path) -> None:
        alone = self.run_checker(config)
        self.assertEqual((together["code"], together["out"], together["err"]),
                         (alone.returncode, alone.stdout.strip(), alone.stderr.strip()))

    def several(self, *names, **modules) -> dict[str, dict]:
        """Configs named by letter, each with challenge `Challenges.X`, solution `AnalysisBase.X` and
        target `Review.x`, checked together, and each compared with its check alone."""
        configs = [self.config(n, targets=[f"Review.{n.lower()}"], challenge=f"Challenges.{n}",
                               solution=f"AnalysisBase.{n}") for n in names]
        found = self.check_many(*configs)
        for config in configs:
            self.assert_same_as_alone(found[config.stem], config)
        return found

    def test_several_challenges_each_get_their_own_outcome(self):
        self.compile("Challenges.A", "theorem Review.a : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        self.compile("Challenges.B", "theorem Review.b : 2 = 2 := by sorry\n")
        self.compile("AnalysisBase.B", "theorem Review.b : 2 = 2 := by sorry\n")
        found = self.several("A", "B")
        self.assertEqual(found["A"]["code"], 0)
        self.assertIn("forbidden axioms", found["B"]["err"])

    def test_a_target_in_another_solution_doesnt_count(self):
        """Together, the solutions share an environment. C's solution lacks its target, which E's
        declares, and C must still fail, as it does alone."""
        self.compile("Challenges.C", "theorem Review.c : 2 = 2 := by sorry\n")
        self.compile("AnalysisBase.C", "theorem Review.other : 1 = 1 := rfl\n")
        self.compile("Challenges.E", "theorem Review.e : 3 = 3 := by sorry\n")
        self.compile("AnalysisBase.E", "theorem Review.e : 3 = 3 := rfl\ntheorem Review.c : 2 = 2 := rfl\n")
        found = self.several("C", "E")
        self.assertIn("must be a theorem", found["C"]["err"])
        self.assertEqual(found["E"]["code"], 0)

    def test_a_target_in_another_challenge_doesnt_count(self):
        self.compile("Challenges.C", "theorem Review.other : 2 = 2 := by sorry\n")
        self.compile("AnalysisBase.C", "theorem Review.c : 2 = 2 := rfl\n")
        self.compile("Challenges.E",
                     "theorem Review.e : 3 = 3 := by sorry\ntheorem Review.c : 2 = 2 := by sorry\n")
        self.compile("AnalysisBase.E", "theorem Review.e : 3 = 3 := rfl\n")
        found = self.several("C", "E")
        self.assertIn("must be a theorem", found["C"]["err"])

    def test_reaching_through_imports_is_seen_together(self):
        self.compile("AnalysisBase.R", "theorem Review.inner : 1 = 1 := rfl\n")
        self.compile("AnalysisBase.Mid", "import AnalysisBase.R\ntheorem Review.mid : 1 = 1 := rfl\n")
        self.compile("Challenges.R", "import AnalysisBase.Mid\ntheorem Review.r : 1 = 1 := by sorry\n")
        self.compile("Challenges.Q", "theorem Review.q : 1 = 1 := by sorry\n")
        self.compile("Challenges.Base", "theorem Review.base : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.Q", "import Challenges.Base\ntheorem Review.q : 1 = 1 := rfl\n")
        found = self.several("R", "Q")
        self.assertIn("reach AnalysisBase.R", found["R"]["err"])
        self.assertIn("reach a challenge", found["Q"]["err"])

    def test_challenges_that_cant_share_an_environment_are_checked_alone(self):
        self.compile("Challenges.A", "def Review.shared : Nat := 1\ntheorem Review.a : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        self.compile("Challenges.B", "def Review.shared : Nat := 1\ntheorem Review.b : 2 = 2 := by sorry\n")
        self.compile("AnalysisBase.B", "theorem Review.b : 2 = 2 := rfl\n")
        found = self.several("A", "B")
        self.assertEqual((found["A"]["code"], found["B"]["code"]), (0, 0))

    def test_a_bad_config_among_several_fails_only_itself(self):
        self.compile("Challenges.A", "theorem Review.a : 1 = 1 := by sorry\n")
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        bad = self.config("Z", targets=[], challenge="Challenges.A", solution="AnalysisBase.A")
        good = self.config("A", targets=["Review.a"], challenge="Challenges.A", solution="AnalysisBase.A")
        found = self.check_many(bad, good)
        self.assertIn("theorem_names is empty", found["Z"]["err"])
        self.assertEqual(found["A"]["code"], 0)

    def replay(self, *modules) -> subprocess.CompletedProcess:
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")
        return subprocess.run([str(ROOT / ".lake/build/bin/check_replay"), *modules], cwd=ROOT, env=env,
                              capture_output=True, text=True)

    def test_kernel_bypass_passes_the_other_checks_and_fails_replay(self):
        """Failure test 27 in section 13 of plan.md. If Lean ever makes the first two checks catch it,
        those assertions fail, and they should then be changed to expect the rejection."""
        self.pair("theorem Review.target : (1 : Nat) = 2 := by sorry\n", KERNEL_BYPASS)
        self.assertEqual(self.axioms("AnalysisBase.T").returncode, 0)
        self.assertEqual(self.check().returncode, 0)
        result = self.replay("AnalysisBase.T")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("kernel rejects", result.stderr)
        self.assertIn("fake", result.stderr)

    def test_replay_passes_clean_code_across_modules(self):
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        self.compile("AnalysisBase.B", "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")
        result = self.replay("AnalysisBase.A", "AnalysisBase.B")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("check_replay: OK", result.stdout)

    def test_replay_refuses_a_project_import_it_isnt_given(self):
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        self.compile("AnalysisBase.B", "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")
        self.assertIn("isn't being replayed", self.replay("AnalysisBase.B").stderr)

    def test_replay_refuses_a_name_declared_in_two_modules(self):
        self.compile("AnalysisBase.A", "def Review.c : Nat := 1\n")
        self.compile("AnalysisBase.B", "def Review.c : Nat := 2\n")
        self.assertIn("declared in both", self.replay("AnalysisBase.A", "AnalysisBase.B").stderr)

    def test_replay_refuses_a_module_with_no_compiled_file(self):
        self.assertEqual(self.replay("AnalysisBase.Missing").returncode, 1)

    def test_replay_timings_change_no_output_and_count_every_declaration(self):
        self.compile("AnalysisBase.A", REPLAY_KINDS)
        self.compile("AnalysisBase.B", "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")
        plain = self.replay("AnalysisBase.A", "AnalysisBase.B")
        self.assertEqual(plain.returncode, 0, plain.stderr)
        for flags in (["--timings", str(self.dir / "t.json")],
                      ["--timings", str(self.dir / "t.json"), "--each"]):
            timed = self.replay(*flags, "AnalysisBase.A", "AnalysisBase.B")
            self.assertEqual((timed.returncode, timed.stdout, timed.stderr),
                             (plain.returncode, plain.stdout, plain.stderr))
            found = json.loads((self.dir / "t.json").read_text(encoding="utf-8"))
            self.assertEqual(set(found["seconds"]), {"read", "import", "compare", "replay", "total"})
            self.assertEqual([m["module"] for m in found["modules"]], ["AnalysisBase.A", "AnalysisBase.B"])
            self.assertEqual(sum(m["declarations"] for m in found["modules"]), found["declarations"])
            self.assertIn(f"({found['declarations']} declarations in 2 modules)", plain.stdout)
            self.assertEqual("slowest" in found, "--each" in flags)
        names = {name for name, _ in found["each"]}
        self.assertTrue({"Review.a", "Review.b", "Review.P", "Review.half", "Review.o"} <= names, names)
        # Constructors and recursors are compared at the end, together, and a mutual block is one
        # declaration, under the name of one of its types.
        self.assertFalse({"Review.P.mk", "Review.Even.rec"} & names, names)
        self.assertEqual(len({"Review.Even", "Review.Odd"} & names), 1, names)
        self.assertLessEqual(len(found["slowest"]), 20)
        self.assertTrue(all(m["seconds"] >= 0 for m in found["modules"]))

    def test_replay_one_at_a_time_rejects_what_replay_rejects(self):
        self.pair("theorem Review.target : (1 : Nat) = 2 := by sorry\n", KERNEL_BYPASS)
        plain = self.replay("AnalysisBase.T")
        timed = self.replay("--timings", str(self.dir / "t.json"), "--each", "AnalysisBase.T")
        self.assertEqual((timed.returncode, timed.stdout, timed.stderr),
                         (1, plain.stdout, plain.stderr))
        self.assertIn("fake", timed.stderr)
        self.assertFalse((self.dir / "t.json").exists())

    def trusted(self, *modules) -> str:
        path = self.dir / "trusted.txt"
        path.write_text("".join(f"{module}\n" for module in modules), encoding="utf-8")
        return str(path)

    def two_modules(self):
        self.compile("AnalysisBase.A", REPLAY_KINDS)
        self.compile("AnalysisBase.B", "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")

    def test_replay_trusts_the_modules_it_is_told_to_and_replays_the_others(self):
        self.two_modules()
        plain = self.replay("AnalysisBase.A", "AnalysisBase.B")
        self.assertEqual(plain.stdout, "check_replay: OK (49 declarations in 2 modules)\n")
        for trusted, replayed, expected in (
                ([], ["AnalysisBase.A", "AnalysisBase.B"], "49 declarations in 2 modules, 0 modules trusted"),
                (["AnalysisBase.A"], ["AnalysisBase.B"], "1 declarations in 1 modules, 1 modules trusted"),
                (["AnalysisBase.A", "AnalysisBase.B"], [], "0 declarations in 0 modules, 2 modules trusted")):
            result = self.replay("--trusted", self.trusted(*trusted), *replayed)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (0, f"check_replay: OK ({expected})\n", ""))

    def test_replay_refuses_a_trusted_module_that_imports_a_replayed_one(self):
        self.two_modules()
        result = self.replay("--trusted", self.trusted("AnalysisBase.B"), "AnalysisBase.A")
        self.assertEqual(result.returncode, 1)
        self.assertIn("AnalysisBase.B is trusted, but imports AnalysisBase.A, which is replayed", result.stderr)

    def test_replay_refuses_a_project_import_that_is_neither_trusted_nor_replayed(self):
        self.two_modules()
        for trusted, replayed in (([], ["AnalysisBase.B"]), (["AnalysisBase.B"], [])):
            result = self.replay("--trusted", self.trusted(*trusted), *replayed)
            self.assertEqual(result.returncode, 1)
            self.assertIn("AnalysisBase.B imports AnalysisBase.A, which isn't being replayed", result.stderr)

    def test_replay_refuses_a_module_both_trusted_and_replayed(self):
        self.two_modules()
        result = self.replay("--trusted", self.trusted("AnalysisBase.A"), "AnalysisBase.A", "AnalysisBase.B")
        self.assertEqual(result.returncode, 1)
        self.assertIn("both trusted and to be replayed", result.stderr)

    def test_replay_refuses_a_name_declared_in_a_trusted_and_in_a_replayed_module(self):
        self.compile("AnalysisBase.A", "def Review.c : Nat := 1\n")
        self.compile("AnalysisBase.B", "def Review.c : Nat := 2\n")
        for trusted, replayed in (("AnalysisBase.A", "AnalysisBase.B"), ("AnalysisBase.B", "AnalysisBase.A")):
            result = self.replay("--trusted", self.trusted(trusted), replayed)
            self.assertEqual(result.returncode, 1)
            self.assertIn("Review.c is declared in both", result.stderr)

    def test_kernel_bypass_in_a_replayed_module_fails_beside_trusted_ones(self):
        self.compile("AnalysisBase.A", REPLAY_KINDS)
        self.compile("AnalysisBase.T", "import AnalysisBase.A\n" + KERNEL_BYPASS)
        result = self.replay("--trusted", self.trusted("AnalysisBase.A"), "AnalysisBase.T")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("kernel rejects", result.stderr)
        self.assertIn("fake", result.stderr)
        # What trusting a module means: the same module, named as trusted, isn't looked at again.
        # Only a receipt from a run that replayed these bytes may put a module on that list.
        result = self.replay("--trusted", self.trusted("AnalysisBase.A", "AnalysisBase.T"))
        self.assertEqual(result.returncode, 0, result.stderr)

    def unimported_reference(self):
        """`X` compiled against an `A` that declared `Review.a`, after which `A` lost it and `C`,
        which `X` doesn't import, declares it. Lean writes no such module from source."""
        self.compile("AnalysisBase.A", "theorem Review.a : 1 = 1 := rfl\n")
        self.compile("AnalysisBase.X", "import AnalysisBase.A\ntheorem Review.x : 1 = 1 := Review.a\n")
        self.compile("AnalysisBase.A", "theorem Review.other : 2 = 2 := rfl\n")
        self.compile("AnalysisBase.C", "theorem Review.a : 1 = 1 := rfl\n")

    def test_replay_with_trust_refuses_a_constant_of_a_module_that_isnt_imported(self):
        self.unimported_reference()
        # The full replay checks the reference against today's `Review.a`, wherever it is.
        full = self.replay("AnalysisBase.A", "AnalysisBase.C", "AnalysisBase.X")
        self.assertEqual(full.returncode, 0, full.stderr)
        expected = ("Review.x of AnalysisBase.X uses Review.a, which neither AnalysisBase.X nor a "
                    "module it imports declares")
        for trusted, replayed in ((["AnalysisBase.A", "AnalysisBase.C"], ["AnalysisBase.X"]),
                                  (["AnalysisBase.A"], ["AnalysisBase.C", "AnalysisBase.X"]),
                                  ([], ["AnalysisBase.A", "AnalysisBase.C", "AnalysisBase.X"])):
            result = self.replay("--trusted", self.trusted(*trusted), *replayed)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(expected, result.stderr)

    def test_replay_with_trust_refuses_a_constant_declared_nowhere(self):
        self.unimported_reference()
        result = self.replay("--trusted", self.trusted("AnalysisBase.A"), "AnalysisBase.X")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("Review.x of AnalysisBase.X uses Review.a", result.stderr)

    def test_the_manifest_lists_the_files_read_and_the_imports_and_checks_nothing(self):
        self.two_modules()
        self.compile("AnalysisBase.T", "import AnalysisBase.A\n" + KERNEL_BYPASS)
        result = self.replay("--manifest", "AnalysisBase.B", "AnalysisBase.T", "AnalysisBase.A")
        self.assertEqual((result.returncode, result.stderr), (0, ""))
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual([row["module"] for row in rows], ["AnalysisBase.B", "AnalysisBase.T", "AnalysisBase.A"])
        self.assertEqual(rows[0]["project"], ["AnalysisBase.A"])
        self.assertEqual(set(rows[0]["external"]), {"Init"})  # Lean may list an import twice.
        self.assertEqual(set(rows[1]["external"]), {"Init", "Lean"})
        self.assertEqual(rows[2]["project"], [])
        self.assertEqual([Path(part).resolve() for part in rows[0]["parts"]],
                         [(self.dir / "AnalysisBase/B.olean").resolve()])
        self.assertEqual(self.replay("--manifest", "AnalysisBase.Missing").returncode, 1)

    def use_cache(self):
        """The replay cache with the real checker: `mfg.incremental_replay` on compiled fixtures,
        with the receipts in a temporary folder."""
        import mfg
        import replaycache
        self.mfg, self.cache = mfg, replaycache
        (self.dir / "state").mkdir()
        env = dict(os.environ, PATH=PATH, LEAN_PATH=f"{self.dir}{os.pathsep}{self.lean_path}")

        def checker(root, name, *args, stdout=None):
            return subprocess.run([str(ROOT / ".lake/build/bin" / name), *args], cwd=ROOT, env=env,
                                  capture_output=True, text=True)
        for name, value in (("lean_exe", checker), ("work_root", lambda: self.dir / "work"),
                            ("state_dir", lambda root: self.dir / "state")):
            patch = mock.patch.object(mfg, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.receipts = self.dir / "work" / "replay-cache" / "receipts.jsonl"

    def incremental(self, *modules, record=True):
        if not hasattr(self, "cache"):
            self.use_cache()
        with contextlib.redirect_stdout(io.StringIO()):
            found = self.mfg.incremental_replay(ROOT, list(modules))
        if record:  # As a landing that passed would.
            self.cache.append_receipts(self.receipts, found.rows(by="a test", tree=""))
        return found

    def test_a_changed_module_is_replayed_with_its_importers_and_the_rest_is_trusted(self):
        a, b, c = "AnalysisBase.A", "AnalysisBase.B", "AnalysisBase.C"
        self.compile(a, REPLAY_KINDS)
        self.compile(b, "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")
        self.compile(c, "def Review.c : Nat := 1\n")
        cold = self.incremental(a, b, c)
        self.assertEqual((cold.problems, cold.replayed, cold.trusted), ([], [a, b, c], 0))
        self.assertEqual(len(self.receipts.read_text(encoding="utf-8").splitlines()), 3)
        warm = self.incremental(a, b, c)
        self.assertEqual((warm.problems, warm.replayed, warm.trusted), ([], [], 3))
        self.compile(b, "import AnalysisBase.A\ntheorem Review.b : 2 = 2 := rfl\n")
        found = self.incremental(a, b, c)
        self.assertEqual((found.problems, found.replayed, found.trusted), ([], [b], 2))
        # A trusted module whose file no longer has the hash of its receipt, and what imports it.
        self.compile(a, REPLAY_KINDS + "theorem Review.more : 2 = 2 := rfl\n")
        found = self.incremental(a, b, c)
        self.assertEqual((found.problems, found.replayed, found.trusted), ([], [a, b], 1))
        self.assertEqual(self.incremental(a, b, c).replayed, [])

    def test_bytes_changed_in_place_are_a_miss(self):
        a = "AnalysisBase.A"
        self.compile(a, "def Review.c : Nat := 1\n")
        self.assertEqual(self.incremental(a).problems, [])
        self.assertEqual(self.incremental(a).trusted, 1)
        path = self.dir / "AnalysisBase/A.olean"
        stat, data = path.stat(), bytearray(path.read_bytes())
        data[-1] ^= 1
        path.write_bytes(bytes(data))
        os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
        self.assertEqual((path.stat().st_size, path.stat().st_mtime_ns), (stat.st_size, stat.st_mtime_ns))
        found = self.incremental(a, record=False)
        self.assertEqual(found.trusted, 0)
        self.assertTrue(found.replayed == [a] or found.problems)

    def test_a_tampered_module_is_caught_with_a_warm_cache(self):
        a, t = "AnalysisBase.A", "AnalysisBase.T"
        self.compile(a, REPLAY_KINDS)
        self.compile(t, "import AnalysisBase.A\ntheorem Review.target : 1 = 1 := Review.a\n")
        self.assertEqual(self.incremental(a, t).problems, [])
        self.assertEqual(self.incremental(a, t).replayed, [])
        self.compile(t, "import AnalysisBase.A\n" + KERNEL_BYPASS)
        found = self.incremental(a, t)
        self.assertEqual((found.replayed, found.trusted), ([t], 1))
        self.assertIn("kernel rejects", found.problems[0])
        self.assertEqual(found.rows(by="a test", tree=""), [])
        self.assertEqual(len(self.receipts.read_text(encoding="utf-8").splitlines()), 2)

    def test_a_tampered_import_is_replayed_with_its_unchanged_importer(self):
        a, b = "AnalysisBase.A", "AnalysisBase.B"
        self.compile(a, "theorem Review.a : 1 = 1 := rfl\n")
        self.compile(b, "import AnalysisBase.A\ntheorem Review.b : 1 = 1 := Review.a\n")
        self.assertEqual(self.incremental(a, b).problems, [])
        self.compile(a, KERNEL_BYPASS.replace("Review.target", "Review.a2")
                     + "theorem Review.a : 1 = 1 := rfl\n")
        found = self.incremental(a, b)
        self.assertEqual((found.replayed, found.trusted), ([a, b], 0))
        self.assertIn("kernel rejects", found.problems[0])

    def test_a_reference_outside_the_imports_fails_the_incremental_replay(self):
        self.unimported_reference()
        a, c, x = "AnalysisBase.A", "AnalysisBase.C", "AnalysisBase.X"
        self.assertEqual(self.incremental(a, c).problems, [])
        found = self.incremental(a, c, x)
        self.assertEqual((found.replayed, found.trusted), ([x], 2))
        self.assertIn("uses Review.a", found.problems[0])

    def test_a_forged_receipt_passes_the_incremental_replay_and_the_full_replay_fails(self):
        """The risk that remains, recorded as failure test 27 records what the first checks miss:
        whoever can write the receipts file can make the incremental replay pass a module the
        kernel never accepted. Only a full replay catches it, which is why step 3 of the proposal
        must bring the full replay as a backstop in the same change that switches the cache on."""
        t = "AnalysisBase.T"
        self.compile(t, KERNEL_BYPASS)
        self.assertIn("kernel rejects", self.incremental(t).problems[0])
        self.assertFalse(self.receipts.exists())
        listing = self.replay("--manifest", t)
        manifest = self.cache.parse_manifest(listing.stdout, [t])
        keys = self.cache.keys(self.cache.context(ROOT), manifest, self.cache.part_hashes(manifest))
        self.cache.append_receipts(self.receipts, [{"key": keys[t]}])
        forged = self.incremental(t, record=False)
        self.assertEqual((forged.problems, forged.replayed, forged.trusted), ([], [], 1))
        self.assertEqual(self.replay(t).returncode, 1)


class SeededBuildTests(unittest.TestCase):
    """A trial's build seeded from main's, with real Lake: what changed is rebuilt, and the rest is
    reused. A small project with no Mathlib, laid out as the project is."""

    LAKEFILE = ('name = "seeded"\n\n[[lean_lib]]\nname = "AnalysisBase"\nsrcDir = "lean"\n'
                'globs = ["AnalysisBase.*"]\n')

    def setUp(self):
        import contextlib
        import io
        import mfg
        self.mfg, self.quiet = mfg, lambda: contextlib.redirect_stdout(io.StringIO())
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.main, self.trial = self.dir / "main", self.dir / "trial"
        self.write(self.main, {
            "lakefile.toml": self.LAKEFILE, "lean-toolchain": (ROOT / "lean-toolchain").read_text(),
            "lean/AnalysisBase.lean": "import AnalysisBase.A\n",
            "lean/AnalysisBase/A.lean": "def Review.a : Nat := 1\n",
            "lean/AnalysisBase/B.lean": "import AnalysisBase.A\ntheorem Review.b : Review.a = 1 := rfl\n",
            "lean/AnalysisBase/C.lean": "def Review.c : Nat := 3\n",
            "lean/AnalysisBase/Gone.lean": "def Review.gone : Nat := 0\n",
        })
        result = self.lake(self.main)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shutil.copytree(self.main, self.trial, ignore=shutil.ignore_patterns(".lake"))

    def write(self, root, files):
        for name, text in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text, encoding="utf-8")

    def lake(self, root):
        # Without the shared artifact cache, which `with-slot` turns on: these small modules are
        # the same on every run, so Lake would take them from the cache and print no "Built" line.
        env = {k: v for k, v in os.environ.items() if k not in self.mfg.CACHE_VARIABLES}
        return subprocess.run(["lake", "build", "AnalysisBase"], cwd=root, env=dict(env, PATH=PATH),
                              capture_output=True, text=True)

    def olean(self, root, module):
        return root / ".lake/build/lib/lean/AnalysisBase" / f"{module}.olean"

    def test_an_unchanged_trial_rebuilds_nothing(self):
        with self.quiet():
            self.mfg.seed_build(self.main, self.trial)
        result = self.lake(self.trial)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("Built AnalysisBase", result.stdout)

    def test_a_changed_source_and_its_dependents_are_rebuilt_and_main_is_untouched(self):
        before = {m: self.olean(self.main, m).read_bytes() for m in ("A", "B")}
        (self.trial / "lean/AnalysisBase/A.lean").write_text("def Review.a : Nat := 2\n", encoding="utf-8")
        with self.quiet():
            self.mfg.seed_build(self.main, self.trial)
        result = self.lake(self.trial)
        # B's proof no longer holds, so a seeded build that trusted the copied B would pass here.
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("AnalysisBase.B", self.mfg.build_failure(result.stdout + result.stderr))
        self.assertIn("Built AnalysisBase.A", result.stdout)
        self.assertNotIn("Built AnalysisBase.C", result.stdout)
        self.assertEqual({m: self.olean(self.main, m).read_bytes() for m in ("A", "B")}, before)

    def test_a_deleted_module_leaves_nothing_compiled_to_import(self):
        (self.trial / "lean/AnalysisBase/Gone.lean").unlink()
        (self.trial / "lean/AnalysisBase/C.lean").write_text("import AnalysisBase.Gone\n", encoding="utf-8")
        with self.quiet():
            self.mfg.seed_build(self.main, self.trial)
        self.assertFalse(self.olean(self.trial, "Gone").exists())
        self.assertTrue(self.olean(self.main, "Gone").exists())
        self.assertNotEqual(self.lake(self.trial).returncode, 0)


# Every kind of declaration the replay treats differently: a mutual block of inductive types with
# constructors and recursors, a structure, recursive definitions, an opaque constant and theorems.
REPLAY_KINDS = """mutual
inductive Review.Even : Nat → Prop
  | zero : Review.Even 0
  | succ : Review.Odd n → Review.Even (n + 1)
inductive Review.Odd : Nat → Prop
  | succ : Review.Even n → Review.Odd (n + 1)
end
structure Review.P where
  n : Nat
  even : Review.Even n
def Review.half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => Review.half n + 1
opaque Review.o : Nat
theorem Review.a : 1 = 1 := rfl
theorem Review.two : Review.Even 2 := .succ (.succ .zero)
def Review.p : Review.P := ⟨2, Review.two⟩
"""


KERNEL_BYPASS = """import Lean
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (Declaration.thmDecl
    { name := `fake, levelParams := [],
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2),
      value := mkConst ``True.intro })

theorem Review.target : (1 : Nat) = 2 := fake
"""


if __name__ == "__main__":
    unittest.main()
