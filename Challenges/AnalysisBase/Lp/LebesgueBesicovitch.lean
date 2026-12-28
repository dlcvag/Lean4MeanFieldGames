/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lebesgue-Besicovitch differentiation and Lebesgue points

Almost-everywhere convergence of closed-ball averages and `L^p` Lebesgue points for locally finite
Borel measures on Euclidean space (Evans-Gariepy, Theorems 1.32 and 1.33).
-/

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Differentiation

variable {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]

/-- **Lebesgue-Besicovitch differentiation theorem** (Evans-Gariepy, Theorem 1.32, p. 53).
For a locally finite Borel measure `μ` on `ℝ^n` and `f ∈ L¹_loc(ℝ^n, μ)`, for `μ`-a.e. `x` the
averages of `f` over `closedBall x r` tend to `f x` as `r → 0⁺`. -/
theorem ae_tendsto_average_closedBall {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  sorry

end Differentiation

section LebesguePoints

variable {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]

/-- **Lebesgue points for Radon measures** (Evans-Gariepy, Theorem 1.33, p. 54).
For a locally finite Borel measure `μ` on `ℝ^n` and `f ∈ L^p_loc(ℝ^n, μ)` with `1 ≤ p < ∞`, for
`μ`-a.e. `x`, `⨍_{B(x,r)} ‖f y - f x‖ ^ p dμ(y) → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average_norm_sub_rpow {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp f (ENNReal.ofReal p) (μ.restrict K)) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end LebesguePoints

end AnalysisBase.Lp
