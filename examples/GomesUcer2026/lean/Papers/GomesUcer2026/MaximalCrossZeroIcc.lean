/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalCrossZeroMain

/-!
# The cross estimate `mDu-shift:mfgsolution` for all `s ∈ [0,T]` (`main.tex` 3012-3105)

**Conditional on Step 2** (`UpsilonImproved`) only. `mDu_shift_Icc_of_step2` combines
`mDu_shift_of_step2` (`s ∈ (0,T)`), `mDu_shift_zero_of_step2` (`s = 0`) and the trivial case
`s = T` (the cylinder of height `0` is null), with one constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Icc

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- The cylinder of height `0` is null. -/
theorem cylinderMeasure_zero (d : ℕ) : cylinderMeasure d 0 = 0 := by
  simp [cylinderMeasure]

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105) for every `s ∈ [0,T]`,
**conditional on Step 2** (`UpsilonImproved`) only. -/
theorem mDu_shift_Icc_of_step2 (hR : RemedyBound D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ → UpsilonImproved D m gr τ a →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C₁, hC₁, h₁⟩ := mDu_shift_of_step2 D hR hm
  obtain ⟨C₀, hC₀, h₀⟩ := mDu_shift_zero_of_step2 D hR hm
  refine ⟨max C₁ C₀, le_max_of_le_left hC₁, fun u gr τ a bT hsol h4 h5 hup s hs y => ?_⟩
  have hA0 : 0 ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d :=
    integral_nonneg fun x => le_max_right _ _
  have hmono : ∀ C : ℝ, 0 ≤ C → C ≤ max C₁ C₀ →
      C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d ≤
        max C₁ C₀ + max C₁ C₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d := fun C _ hC => by
    nlinarith [mul_le_mul_of_nonneg_right hC hA0]
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    exact (h₀ u gr τ a bT hsol h4 h5 hup y).trans (hmono C₀ hC₀ (le_max_right _ _))
  rcases hs.2.eq_or_lt with hT | hT
  · subst hT
    rw [sub_self, cylinderMeasure_zero, integral_zero_measure]
    have : 0 ≤ max C₁ C₀ := le_max_of_le_left hC₁
    positivity
  · exact (h₁ u gr τ a bT hsol h4 h5 hup s ⟨h0, hT⟩ y).trans
      (hmono C₁ hC₁ (le_max_left _ _))

end Icc

end

end Papers.GomesUcer2026
