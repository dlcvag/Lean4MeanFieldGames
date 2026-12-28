/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: approximate limits, approximate continuity and approximate differentiability

Definitions only. This file is part of the trusted specification layer. Both `ℝ^n` and `ℝ^m`
carry the Euclidean norm, `ℒⁿ` is `MeasureTheory.volume`, and densities are taken with respect to
closed balls `B(x, r)` as `r → 0⁺`.

## Main definitions

* `AnalysisBase.Lp.HasApproxLimit` (Evans–Gariepy 2015, Definition 1.27, p. 56).
* `AnalysisBase.Lp.ApproxContinuousAt` (Evans–Gariepy 2015, Definition 1.29, p. 58).
* `AnalysisBase.Lp.HasApproxFDerivAt` and `AnalysisBase.Lp.ApproxDifferentiableAt`
  (Evans–Gariepy 2015, Definition 6.1, p. 262).
-/

set_option autoImplicit false

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- **Approximate limit** (Evans–Gariepy, Definition 1.27, p. 56): `l` is the approximate limit of
`f : ℝ^n → ℝ^m` at `x` if for every `ε > 0`,
`ℒⁿ(B(x, r) ∩ {|f - l| ≥ ε}) / ℒⁿ(B(x, r)) → 0` as `r → 0⁺`. -/
def HasApproxLimit {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ =>
    volume (closedBall x r ∩ {y | ε ≤ ‖f y - l‖}) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0)

/-- **Approximate continuity** (Evans–Gariepy, Definition 1.29, p. 58): `f : ℝ^n → ℝ^m` is
approximately continuous at `x ∈ ℝ^n` if `ap lim_{y → x} f(y) = f(x)`, i.e.
`HasApproxLimit f x (f x)`. -/
def ApproxContinuousAt {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasApproxLimit f x (f x)

/-- **Approximate derivative at a point** (Evans–Gariepy, Definition 6.1, p. 262): the linear map
`L : ℝ^n →L[ℝ] ℝ^m` is an approximate derivative of `f : ℝ^n → ℝ^m` at `x ∈ ℝ^n` if for every
`ε > 0`, `ℒⁿ(B(x, r) ∩ {y | ε |y - x| < |f(y) - f(x) - L(y - x)|}) / ℒⁿ(B(x, r)) → 0` as
`r → 0⁺`.

Stated with `ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖` (equation `(⋆)` on p. 262) to avoid division
by zero at `y = x`; see `hasApproxFDerivAt_iff_hasApproxLimit` for the equivalence with
`HasApproxLimit` on the punctured difference quotient, and `LinearMap.toContinuousLinearMap` for
automatic continuity of every `ℝ`-linear map on finite-dimensional `ℝ^n`. -/
def HasApproxFDerivAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ =>
    volume (closedBall x r ∩ {y | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}) /
      volume (closedBall x r)) (𝓝[>] 0) (𝓝 0)

/-- **Approximate differentiability at a point** (Evans–Gariepy, Definition 6.1, p. 262):
`f : ℝ^n → ℝ^m` is approximately differentiable at `x ∈ ℝ^n` if there exists a linear map
`L : ℝ^n →L[ℝ] ℝ^m` such that `HasApproxFDerivAt f L x`. -/
def ApproxDifferentiableAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m), HasApproxFDerivAt f L x

end AnalysisBase.Lp
