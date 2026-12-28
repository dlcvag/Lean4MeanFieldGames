/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalCrossZeroIcc
import Papers.GomesUcer2026.StrongFinal2

/-!
# The cross estimate `mDu-shift:mfgsolution` for `s ∈ [0,T]`, unconditionally

`mDu_shift_zero` and `mDu_shift_Icc` are `mDu_shift_zero_of_step2` and `mDu_shift_Icc_of_step2`
with the hypothesis `UpsilonImproved D m gr τ a` replaced by Assumption 5 (`HighestOrderFree D`),
as `mDu_shift` (`StrongFinal2.lean`) does for `s ∈ (0,T)`: the conclusion of Lemma
`lem:upsilon-improved` is `upsilon_improved`, applied to the finite VI-solution given by
`strong_is_weak_cyl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Final

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105) for `s = 0`, unconditionally
under Assumptions 4 (`RemedyBound`) and 5 (`HighestOrderFree`). -/
theorem mDu_shift_zero (hR : RemedyBound D) (hF : HighestOrderFree D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ →
      ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + 0, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - 0)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C, hC0, hC⟩ := mDu_shift_zero_of_step2 D hR hm
  refine ⟨C, hC0, fun u gr τ a bT hsol h4 h5 y => ?_⟩
  exact hC u gr τ a bT hsol h4 h5
    (upsilon_improved D hF (strong_is_weak_cyl D hsol h4) h4) y

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105) for every `s ∈ [0,T]`,
unconditionally under Assumptions 4 (`RemedyBound`) and 5 (`HighestOrderFree`). -/
theorem mDu_shift_Icc (hR : RemedyBound D) (hF : HighestOrderFree D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C, hC0, hC⟩ := mDu_shift_Icc_of_step2 D hR hm
  refine ⟨C, hC0, fun u gr τ a bT hsol h4 h5 s hs y => ?_⟩
  exact hC u gr τ a bT hsol h4 h5
    (upsilon_improved D hF (strong_is_weak_cyl D hsol h4) h4) s hs y

end Final

end

end Papers.GomesUcer2026
