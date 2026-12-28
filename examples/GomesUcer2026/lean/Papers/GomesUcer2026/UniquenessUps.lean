/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessTested

/-!
# Convex combinations of strict test values, and the solution as a strict test value

* `strictTest_of_solution`: a solution `u` (with `FourBounds`, `FifthBound`) is a `StrictTest`
  (`main.tex` 3834-3840: `(-u_t^{ac} + H(Du,0))⁺ ∈ L^{β'}` is `FifthBound`);
* `StrictTest.convex`: `(1-λ)u + λυ` is a `StrictTest` (`main.tex` 3787-3792: the three conditions
  are preserved under convex combinations, using the convexity of `H(z,·,0)` for the last one).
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

section Ups

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- The solution's own `u` is a strict test value (`main.tex` 3834-3840). -/
theorem strictTest_of_solution (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    StrictTest D u gr τ a bT := by
  have hvi := strong_is_weak_cyl D hsol h4
  exact ⟨hvi.2.2.1, hvi.2.2.2.1, h4.2.1, mu_improved_singular D hvi h4,
    mu_improved_terminal D hvi h4, (acPart_of_fifthBound D.hβ h5).2⟩

/-- **The convex combination of two strict test values is a strict test value.** -/
theorem StrictTest.convex (hu : StrictTest D u gr τ a bT) (hυ : StrictTest D υ gυ τυ aυ bυ)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    StrictTest D (fun z => (1 - lam) * u z + lam * υ z)
      (fun z => (1 - lam) • gr z + lam • gυ z) ((1 - lam) • τ + lam • τυ)
      (fun x => (1 - lam) * a x + lam * aυ x) (fun x => (1 - lam) * bT x + lam * bυ x) := by
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.2 h1
  have hadm := admissible_convex D (m := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => le_rfl)
    (integrable_zero _ _ _) hu.toAdmissible hυ.toAdmissible h0 h1
  refine ⟨hadm.bv, hadm.traces, hadm.grad_memLp, hadm.sing_nonneg, hadm.terminal_le, ?_⟩
  -- the stricter Hamilton-Jacobi bound
  have hA := hu.hjb_upper0
  have hB := hυ.hjb_upper0
  have hdom : MemLp (fun z => (1 - lam) * max (-(τ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gr z) 0) 0 + lam * max (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) 0) 0) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (hA.const_mul (1 - lam)).add (hB.const_mul lam)
  have hglam : AEStronglyMeasurable (fun z => (1 - lam) • gr z + lam • gυ z)
      (cylinderMeasure d T) :=
    (hu.grad_memLp.aestronglyMeasurable.const_smul (1 - lam)).add
      (hυ.grad_memLp.aestronglyMeasurable.const_smul lam)
  have hH0 : AEStronglyMeasurable (fun z => D.H z ((1 - lam) • gr z + lam • gυ z) 0)
      (cylinderMeasure d T) :=
    aesm_H_comp D (m := fun _ => (0 : ℝ≥0)) hglam aestronglyMeasurable_const
  have hrn := rnDeriv_lincomb (T := T) τ τυ (1 - lam) lam
  refine hdom.mono ?_ ?_
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((SignedMeasure.measurable_rnDeriv _ _).neg.aestronglyMeasurable.add hH0)
  · filter_upwards [hrn, H_convexOn D] with z hz hconv
    have hc := (hconv 0).2 (mem_univ (gr z)) (mem_univ (gυ z)) hl1 h0 (by ring)
    simp only [smul_eq_mul] at hc
    have hA0 := le_max_left (-(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) 0) 0
    have hB0 := le_max_left (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0
    have hA1 := le_max_right (-(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) 0) 0
    have hB1 := le_max_right (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0
    have e1 := mul_le_mul_of_nonneg_left hA0 hl1
    have e2 := mul_le_mul_of_nonneg_left hB0 h0
    have e3 := mul_nonneg hl1 hA1
    have e4 := mul_nonneg h0 hB1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (add_nonneg e3 e4)]
    refine max_le ?_ (add_nonneg e3 e4)
    rw [hz]
    nlinarith [e1, e2, hc]

end Ups

end

end Papers.GomesUcer2026
