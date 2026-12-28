/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Banach Space Complements from Friedman

Target statements for Friedman, *Foundations of Modern Analysis* (1982), Theorems 4.8.3 and 4.10.3.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Theorem 4.8.3 (p. 152).** Quantitative Hahn–Banach separation of a point `x₀` at
positive distance `d = Metric.infDist x₀ (Y : Set E) > 0` from a subspace `Y` by a functional `f`
with `f x₀ = 1`, `‖f‖ = 1 / d`, and `f y = 0` for all `y ∈ Y`. -/
theorem exists_dual_apply_eq_one_norm_eq_inv_infDist
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : Submodule 𝕜 E) {x₀ : E} (hd : 0 < Metric.infDist x₀ (Y : Set E)) :
    ∃ f : StrongDual 𝕜 E,
      f x₀ = 1 ∧ ‖f‖ = 1 / Metric.infDist x₀ (Y : Set E) ∧ ∀ y ∈ Y, f y = 0 := by
  sorry

/-- **Friedman, Theorem 4.10.3 (p. 159).** In any normed linear space `E` over `𝕜` (`ℝ` or `ℂ`),
not necessarily complete, a subset `B ⊆ E` whose image under every continuous linear functional is
bounded is norm-bounded. -/
theorem isBounded_of_forall_dual_isBounded
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {B : Set E} (hB : ∀ f : StrongDual 𝕜 E, Bornology.IsBounded (f '' B)) :
    Bornology.IsBounded B := by
  sorry

end AnalysisBase.FunctionalAnalysis
