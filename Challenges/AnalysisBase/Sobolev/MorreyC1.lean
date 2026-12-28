/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Morrey's inequality and Poincaré's inequality on balls for $C^1$ functions

The three targets are the ball-average potential estimate, Morrey's inequality, and
Poincaré's inequality on balls for `1 ≤ p ≤ ∞`, with the signatures of
`AnalysisBase.Sobolev.MorreyC1`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

/-- The average oscillation on a ball is bounded by the derivative potential. -/
theorem ball_average_potential_estimate_c1 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
          ⨍ y in Metric.ball x r, |u y - u x| ≤
            C * ∫ y in Metric.ball x r, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n : ℝ)) := by
  sorry

/-- For finite exponents above the dimension, bound oscillation and the uniform norm. -/
theorem morrey_inequality_c1 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) :
    let γ : ℝ := 1 - (n : ℝ) / p.toReal
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u →
        (∀ x y : EuclideanSpace ℝ (Fin n),
          ‖u x - u y‖ₑ ≤
            ENNReal.ofReal C * ‖x - y‖ₑ ^ γ * eLpNorm (fderiv ℝ u) p volume) ∧
        (⨆ x : EuclideanSpace ℝ (Fin n), ‖u x‖ₑ) ≤
          ENNReal.ofReal C * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
  sorry

/-- On a ball, bound the mean deviation for every `1 ≤ p ≤ ∞`. -/
theorem ball_poincare_c1 {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
          eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p
              (volume.restrict (Metric.ball x r)) ≤
            ENNReal.ofReal C * ENNReal.ofReal r *
              eLpNorm (fderiv ℝ u) p (volume.restrict (Metric.ball x r)) := by
  sorry

end AnalysisBase.Sobolev
