/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the heat kernel and the heat convolution formulas

Definitions only. This file is part of the trusted specification layer. It follows Evans 2010,
Section 2.3.1, pp. 45–50.

## Main definitions

* `PDEBase.Parabolic.heatKernel`: the fundamental solution
  `Φ(x, t) = (4πt)^{-n/2} exp(-|x|²/(4t))`, meaningful for `t > 0`.
* `PDEBase.Parabolic.heatCauchy`: `u(x, t) = ∫ Φ(x - y, t) g(y) dy` (formula (5), p. 47).
* `PDEBase.Parabolic.heatDuhamel`: `u(x, t) = ∫₀ᵗ ∫ Φ(x - y, t - s) f(y, s) dy ds`
  (formula (13), p. 50).
-/

section Kernel

open MeasureTheory Real

noncomputable section

namespace PDEBase.Parabolic

/-- The fundamental solution of the heat equation on `ℝⁿ`:
`Φ(x, t) = (4πt)^{-n/2} exp(-|x|²/(4t))`. It is meaningful for `t > 0` (Evans §2.3.1). -/
def heatKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t))

end PDEBase.Parabolic

end

end Kernel

section Cauchy

open MeasureTheory Real Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-- Convolution of an initial datum `g : ℝⁿ → ℝ` with the fundamental solution `Φ` of the heat
equation (Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, formula (5), p. 47):
`u(x, t) = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy` for `x ∈ ℝⁿ` and `t > 0`. -/
def heatCauchy {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) t * g y

end PDEBase.Parabolic

end

end Cauchy

section Duhamel

open MeasureTheory Real Set Filter Topology Metric intervalIntegral
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Definition of Duhamel's formula -/

/-- Duhamel's formula for the nonhomogeneous heat equation with zero initial data
(Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, formula (13), p. 50):
`u(x, t) = ∫₀ᵗ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy ds` for `x ∈ ℝⁿ` and `t > 0`. -/
def heatDuhamel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s

end PDEBase.Parabolic

end

end Duhamel
