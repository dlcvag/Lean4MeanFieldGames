/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessHJB
import Papers.GomesUcer2026.StrongBVAdmissible
import Papers.GomesUcer2026.StrongFinal

/-!
# Step 2.14 of the uniqueness proof: a `C¹` test with `υ(T) ≤ u_T` is admissible

Gomes and Üçer, `main.tex` 3768-3775: "for each fixed `n`, `υ_n ∈ C¹` and `υ_n(T,·) ≤ u_T`, hence
`υ_n` satisfies `Dupsilon.Lalpha`, `upsilon.jumps.forward`, `upsilon-HJB-upper` and
`mDupsilon-shift-L1`". Formally `admissible_of_c1Test` (a generalization of `admissible_uT`, which
is the case `φ = u_T`, `φ_t = 0`), for a density `m ≥ 0` in `L¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Adm

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- **A periodic `C¹` test with `φ(T,·) ≤ u_T` is an admissible BV test value**
(`main.tex` 3768-3775), with `Dφ`, `φ_t dz`, and the face traces. -/
theorem admissible_of_c1Test (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmint : Integrable m (cylinderMeasure d T)) (φ : C1PeriodicTest d)
    (hφ : ∀ x, φ.toCylinder (T, x) ≤ terminalValue D x) :
    AdmissibleBV D m φ.toCylinder (testGradient φ)
      ((cylinderMeasure d T).withDensityᵥ φ.timeDeriv) (fun x => φ.toCylinder (0, x))
      (fun x => φ.toCylinder (T, x)) := by
  have hα := D.hα
  have hDφ : MemLp (testGradient φ) ⊤ (cylinderMeasure d T) := memLp_top_testGradient φ
  have hup0 : HJBUpper D 0 (fun _ : Q d => (0 : E d)) :=
    hjbUpper_of_memLp_top D (memLp_const (0 : E d))
  have hup := HJBUpper.add_test D (aestronglyMeasurable_const) hup0
    (φ.timeDeriv_memLp_top T) hDφ 1
  refine ⟨hasAnisotropicBV_c1 D.hT φ, hasTimeTraces_c1 D.hT φ, hDφ.mono_exponent le_top, ?_,
    Eventually.of_forall hφ, ?_, ?_⟩
  · intro A hA
    rw [singularPart_withDensityᵥ] <;>
      first | simp | exact (φ.timeDeriv_memLp_top T).integrable le_top
  · exact (by simpa using hup : HJBUpper D ((cylinderMeasure d T).withDensityᵥ φ.timeDeriv)
      (testGradient φ))
  · obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top hDφ.norm
    exact ShiftBound.of_bdd (by linarith) hm0 hmint hDφ.aestronglyMeasurable (M := M)
      (by simpa using hM)

end Adm

end

end Papers.GomesUcer2026
