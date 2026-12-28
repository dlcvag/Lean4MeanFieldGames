/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Sobolev.LipschitzTrace

/-!
# Challenge: the area formula on Lipschitz graphs

`dS = surfaceHausdorff n` is the `n`-dimensional Hausdorff measure on `ℝ^(n+1)` normalized as in
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §2.1, and
`e : ℝ^(n+1) ≃ ℝ × ℝ^n` a rigid motion.

* The area formula on the graph of a Lipschitz `γ : ℝ^n → ℝ`: Evans and Gariepy, §3.3, Theorem 3.9
  and §3.3.4.B.
* The same on the part of the boundary of a set lying in the ball of a fitting graph chart.
* The normalized measure is Mathlib's Euclidean Hausdorff measure `μHE[n]`.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal Gradient
open AnalysisBase.Sobolev

namespace AnalysisBase.Domains

variable {n : ℕ}

/-- The surface measure of the trace theorems is the Euclidean Hausdorff measure `μHE[n]`. -/
theorem surfaceHausdorff_eq_euclideanHausdorffMeasure (n : ℕ) :
    surfaceHausdorff n = (μHE[n] : Measure (Ambient (n + 1))) := by
  sorry

/-- **The area formula on a Lipschitz graph in `ℝ^(n+1)`**: for a rigid motion `e` of `ℝ^(n+1)`
onto `ℝ × ℝ^n`, a Lipschitz `γ : ℝ^n → ℝ` and Borel `g ≥ 0`,
`∫_graph g dS = ∫ g(e⁻¹(γ y, y)) √(1 + |∇γ y|²) dy`, where `dS` is the normalized `n`-dimensional
Hausdorff measure (Evans and Gariepy, §3.3, Theorem 3.9 and §3.3.4.B). -/
theorem lintegral_surfaceHausdorff_range_graph (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n)
    {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in range (fun y => e.symm (WithLp.toLp 2 (γ y, y))), g x ∂surfaceHausdorff n =
      ∫⁻ y, g (e.symm (WithLp.toLp 2 (γ y, y))) *
        ENNReal.ofReal (√(1 + ‖∇ γ y‖ ^ 2)) := by
  sorry

/-- **The area formula on the boundary, in a chart**: if the chart `c` fits `Ω` at `x₀`, then the
integral of a Borel `g ≥ 0` over the part of `∂Ω` in the chart ball is
`∫ g(x(y)) √(1 + |∇γ y|²) dy` over those `y` whose graph point `x(y)` lies in the ball. -/
theorem lintegral_boundaryMeasure_ball_of_fits {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (h : c.Fits Ω x₀) {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in ball x₀ c.radius, g x ∂boundaryMeasure Ω =
      ∫⁻ y, (ball x₀ c.radius).indicator g (c.motion.symm (WithLp.toLp 2 (c.graph y, y))) *
        ENNReal.ofReal (√(1 + ‖∇ c.graph y‖ ^ 2)) := by
  sorry

end AnalysisBase.Domains
