/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Hardy–Littlewood Maximal Function and Lebesgue Differentiation Theorem

Independent challenge statements for `AnalysisBase.Lp.MaximalFunction`.
-/

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- **Hardy–Littlewood Weak `(1, 1)` Inequality**: for `f ∈ L¹(ℝ^d)`, the centered closed-ball
Hardy–Littlewood maximal function is almost everywhere strongly measurable and satisfies the
weak-type `(1, 1)` estimate with constant `5^d`. -/
theorem hardy_littlewood_weak_type
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) =>
        ⨆ r : {r : ℚ // 0 < r},
          (volume (closedBall x (r : ℝ)))⁻¹ *
            ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∀ t : ℝ≥0∞,
      t * volume {x : EuclideanSpace ℝ (Fin d) |
        t < ⨆ r : {r : ℚ // 0 < r},
          (volume (closedBall x (r : ℝ)))⁻¹ *
            ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume} ≤
        ENNReal.ofReal ((5 : ℝ) ^ d) *
          eLpNorm f 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  sorry

/-- **Hardy–Littlewood Strong `(p, p)` Inequality**: for `1 < p ≤ ∞`, there exists a constant
`C > 0` depending only on `p` and `d` such that the centered closed-ball Hardy–Littlewood maximal
operator maps `L^p(ℝ^d)` boundedly into `L^p(ℝ^d)`. -/
theorem hardy_littlewood_strong_type
    {d : ℕ} [NeZero d]
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        MemLp f p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        MemLp
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ⨆ r : {r : ℚ // 0 < r},
              (volume (closedBall x (r : ℝ)))⁻¹ *
                ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
          p (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        eLpNorm
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ⨆ r : {r : ℚ // 0 < r},
              (volume (closedBall x (r : ℝ)))⁻¹ *
                ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
          p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal C *
            eLpNorm f p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  sorry

/-- **Lebesgue Differentiation Theorem**: for a locally integrable function `f : ℝ^d → ℝ`,
for almost every `x ∈ ℝ^d`, the average of `f` over `closedBall x r` converges to `f x` as
`r → 0⁺`, and `x` is a Lebesgue point (`⨍_{B(x, r)} ‖f y - f x‖ dy → 0` as `r → 0⁺`). -/
theorem lebesgue_differentiation_theorem
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable f (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Tendsto
        (fun r : ℝ =>
          ⨍ y in closedBall x r, f y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] (0 : ℝ)) (𝓝 (f x)) ∧
      Tendsto
        (fun r : ℝ =>
          ⨍ y in closedBall x r, ‖f y - f x‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  sorry

end AnalysisBase.Lp
