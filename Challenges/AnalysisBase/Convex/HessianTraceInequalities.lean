/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: trace inequalities and the Hessian of a convex function
-/

open Set Filter Metric
open scoped InnerProductSpace Topology

namespace AnalysisBase.Convex

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Operator norm at most the trace.** A positive semidefinite linear map `P` on a
finite-dimensional real inner product space satisfies `‖P‖ ≤ tr P`. -/
theorem opNorm_le_trace_of_isPositive {P : E →L[ℝ] E} (hP : (P : E →ₗ[ℝ] E).IsPositive) :
    ‖P‖ ≤ LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) := by
  sorry

/-- **A positive semidefinite map against a negative semidefinite one has nonpositive trace.**
If `A` and `-B` are positive semidefinite then `tr (A ∘ B) ≤ 0`; `A` and `B` need not commute. -/
theorem trace_comp_nonpos_of_isPositive_neg {A B : E →ₗ[ℝ] E} (hA : A.IsPositive)
    (hB : (-B).IsPositive) : LinearMap.trace ℝ E (A ∘ₗ B) ≤ 0 := by
  sorry

end Trace

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Hessian of a `C²` function convex on an open set is positive semidefinite.** -/
theorem fderiv_fderiv_nonneg_of_convexOn_isOpen {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hconv : ConvexOn ℝ U f) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  sorry

/-- **The Hessian of a `C²` function convex on a closed ball is positive semidefinite on the
ball**, boundary included. -/
theorem fderiv_fderiv_nonneg_of_convexOn_closedBall {f : E → ℝ} (hf : ContDiff ℝ 2 f) {c : E}
    {r : ℝ} (hr : 0 < r) (hconv : ConvexOn ℝ (closedBall c r) f) {p : E}
    (hp : p ∈ closedBall c r) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) p v v := by
  sorry

end Hessian

end AnalysisBase.Convex
