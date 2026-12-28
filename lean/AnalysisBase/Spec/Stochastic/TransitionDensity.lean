/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Specification: the transition density of Brownian motion

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, (2.2.1)–(2.2.2), gives the finite-dimensional laws
of `n`-dimensional Brownian motion started at `x` through the density
`p(t, x, y) = (2πt)^{-n/2} exp(-|x - y|² / 2t)`, for `y ∈ ℝⁿ` and `t > 0`.

## Main definitions

* `AnalysisBase.Stochastic.transitionDensity`: the density `p(t, x, y)`.
-/

open scoped Real

namespace AnalysisBase.Stochastic

/-- The **transition density of `n`-dimensional Brownian motion** (Øksendal, before (2.2.1)):
`p(t, x, y) = (2πt)^{-n/2} exp(-|x - y|² / (2t))`. It is meant for `t > 0`. At `t ≤ 0` its value is
a junk value: Øksendal's convention `p(0, x, y) dy = δ_x(y)` is not a function, and is not encoded
here. -/
noncomputable def transitionDensity (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))

end AnalysisBase.Stochastic
