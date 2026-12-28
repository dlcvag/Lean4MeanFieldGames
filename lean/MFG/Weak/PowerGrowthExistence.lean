/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VanishingRegularization
import MFG.Weak.PowerGrowthApriori

/-!
# Existence of a variational solution under power growth

For each `ε > 0` the regularized variational inequality has a solution. The solutions at
`ε = 1 / (n + 1)` are uniformly bounded in the reflexive product space, by the a priori bound.
The library's vanishing-regularization theorem
`AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi` therefore gives a strong
variational solution `w ∈ K` for the unregularized mean-field game operator `A`.
-/

open MFG.Systems.PowerGrowth

namespace MFG.Weak.PowerGrowth

/-- The unregularized mean-field game operator has a strong variational solution. -/
theorem exists_unregularized_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow, 0 ≤ A hmon hpow hV w (v - w) := by
  obtain ⟨w, hbdd, hw⟩ := exists_bounded_regularized_vi_sequence hmon hpow hV
  obtain ⟨w₀, _, hw₀, _, _, hvi⟩ :=
    AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi_of_isBounded
      (reflexive_X hpow) (convex_K hpow) (isClosed_K hpow)
      (isMonotoneOperator_A hmon hpow hV)
      (isMonotoneOperator_valueRegularizer hpow)
      (isHemicontinuousOperator_A hmon hpow hV)
      (ε := fun n => 1 / ((n : ℝ) + 1))
      (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (hw n).1) (fun n => (hw n).2)
      hbdd
  exact ⟨w₀, hw₀, hvi⟩

end MFG.Weak.PowerGrowth
