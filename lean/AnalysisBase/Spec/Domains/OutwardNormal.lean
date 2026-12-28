/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Sobolev.LipschitzTrace

/-!
# The outward unit normal of a Lipschitz boundary: definitions

For an open set of `ℝ^(n+1)` lying locally above the graph of a Lipschitz function `γ`, after a
rigid motion, the outward unit normal at the graph point over `y` is, in the coordinates of the
chart, `(-1, ∇γ y) / √(1 + |∇γ y|²)` (Evans, *Partial Differential Equations*, 2nd ed.,
Appendix C.1; Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
§4.3). The first coordinate of the chart is the normal one and the set lies above the graph, so the
normal points towards smaller first coordinate.

* `graphNormal γ y`: that vector in `ℝ × ℝ^n`. Where `γ` isn't differentiable, `∇γ y = 0` and the
  value is `(-1, 0)`; such `y` form a Lebesgue null set.
* `LipschitzChart.outwardNormal c x`: the normal of the chart `c`, rotated back to `ℝ^(n+1)`.
* `IsOutwardNormal Ω ν`: `ν` is Borel and, for every chart fitting `Ω` at some point, equals the
  chart's normal almost everywhere on the part of `∂Ω` inside the chart ball, for the surface
  measure `boundaryMeasure Ω`.
-/

open MeasureTheory Metric
open scoped Gradient

namespace AnalysisBase.Domains

variable {n : ℕ}

/-- The unit vector `(-1, ∇γ y) / √(1 + |∇γ y|²)` of `ℝ × ℝ^n`: the downward unit normal of the
graph of `γ` at the point over `y`. -/
noncomputable def graphNormal (γ : Ambient n → ℝ) (y : Ambient n) : ChartSpace n :=
  (√(1 + ‖∇ γ y‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ γ y)

/-- The outward unit normal given by a graph chart: the normal of the graph at the point below
`x` in chart coordinates, rotated back by the linear part of the chart's rigid motion. -/
noncomputable def LipschitzChart.outwardNormal (c : LipschitzChart n) (x : Ambient (n + 1)) :
    Ambient (n + 1) :=
  c.motion.linearIsometryEquiv.symm (graphNormal c.graph (c.motion x).snd)

/-- `ν` is an outward unit normal of `Ω ⊆ ℝ^(n+1)`: it is Borel and, for every graph chart `c`
fitting `Ω` at a point `x₀`, it equals the normal of `c` at `H^n`-almost every point of `∂Ω` in the
chart ball. -/
def IsOutwardNormal (Ω : Set (Ambient (n + 1))) (ν : Ambient (n + 1) → Ambient (n + 1)) : Prop :=
  Measurable ν ∧ ∀ (c : LipschitzChart n) (x₀ : Ambient (n + 1)), c.Fits Ω x₀ →
    ∀ᵐ x ∂AnalysisBase.Sobolev.boundaryMeasure Ω, x ∈ ball x₀ c.radius → ν x = c.outwardNormal x

end AnalysisBase.Domains
