/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import PDEBase.Parabolic.HeatDuhamelForcing.Basic
import PDEBase.Parabolic.HeatDuhamelForcing.TimeDerivative
import PDEBase.Parabolic.HeatDuhamelForcing.Representation

/-!
# Duhamel's formula for the viscous heat equation with a bounded forcing

For `ε > 0` and a forcing `f(x, s)`, continuous and bounded on `ℝⁿ × [0, T]` with `f(·, s)` of
class `C¹` and `D_x f` continuous and bounded, the function
`v(x, t) = ∫₀ᵗ (S(t - s) f(·, s))(x) ds`, with `S(t) g = heatCauchy g · (ε t)`, solves
`v_t - ε Δv = f` with `v(·, 0) = 0` (H. V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 1, where the solution of the viscous equation is taken from the literature).

## Main declarations

* `heatDuhamelBounded`: the function `v(x, t) = ∫₀ᵗ (S(t - s) f(·, s))(x) ds`.
* `IsDuhamelForcingOn`: the hypotheses on the forcing `f` on `ℝⁿ × [0, T]`.
* `heatDuhamelBounded_item1`: `v` is continuous on `ℝⁿ × [0, T]`, `v(·, 0) = 0`, `|v| ≤ t sup |f|`.
* `heatDuhamelBounded_item2`: `v(·, t)` is `C²`, `‖Dv‖ ≤ 2 c₁ (t / ε)^{1/2} sup |f|` and
  `‖D²v‖ ≤ 2 c₁ (t / ε)^{1/2} sup |D_x f|`, with `c₁ = 2^{n/2}`, and the derivatives are
  continuous on `ℝⁿ × (0, T]`.
* `heatDuhamelBounded_isHeatRegular`, `heatDuhamelBounded_pde_on`: `v` is a classical solution of
  `v_t - ε Δv = f` on `ℝⁿ × (0, T)`.
* `heat_viscous_duhamel_representation`: a bounded classical solution with `w(·, 0) = g` is
  `S(t) g + v`.

The proof of the time derivative follows the plan of the packet `TRAN-HEAT-BOUNDED-DUHAMEL`:
`v(x, t) = ∫₀ᵗ (f + ε Δv)(x, σ) dσ` by Fubini on the triangle `0 < s < σ < t` and the fundamental
theorem of calculus in `σ` for `S(σ - s) f(·, s)` (the integrable singularity `(σ - s)^{-1/2}`
comes from `D² S g = D S (D g)`). The time integral is rescaled to `u ∈ (0, 1)` by `s = t (1 - u)`
so that all the dominated convergence arguments are on a fixed interval.

This module is an umbrella that imports its pieces, in `PDEBase/Parabolic/HeatDuhamelForcing/`:

* `Basic`: The Duhamel integral and its spatial derivatives
* `TimeDerivative`: The time derivative and the Laplacian
* `Representation`: The forcing on `ℝⁿ × [0, T]` and the representation
-/
