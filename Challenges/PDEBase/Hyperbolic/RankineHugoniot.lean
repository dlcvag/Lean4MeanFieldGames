/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.ConservationLaw

/-!
# Challenge: The Rankine–Hugoniot condition

Target from `PDEBase.Hyperbolic.RankineHugoniot`: a piecewise-constant function is an integral
solution exactly when the Rankine–Hugoniot condition holds (Evans, §3.4.1).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Hyperbolic

/-- **Rankine–Hugoniot characterization of piecewise-constant integral solutions**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.1, equations (10)–(12), printed
pp. 138–140).

Suppose `g : ℝ → ℝ` equals `u_l` for `x < x₀` and `u_r` for `x > x₀`, and `u : ℝ → ℝ → ℝ` equals
`u_l` for `x < x₀ + σ t` and `u_r` for `x > x₀ + σ t` whenever `t > 0`. Then `u` is an integral
solution of `u_t + F(u)_x = 0`, `u(·, 0) = g` (`IsIntegralSolution F g u`) if and only if the
Rankine–Hugoniot jump condition `F u_l - F u_r = σ * (u_l - u_r)` holds.

Because the shock line `x = x₀ + σ t` in `ℝ × (0, ∞)` and the point `{x₀}` in `ℝ` have Lebesgue
measure zero, the equivalence holds regardless of the values assigned to `u` along the line or to
`g` at `x₀`. -/
theorem isIntegralSolution_piecewiseConst_iff {F g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {u_l u_r x₀ σ : ℝ}
    (hg_l : ∀ x : ℝ, x < x₀ → g x = u_l)
    (hg_r : ∀ x : ℝ, x₀ < x → g x = u_r)
    (hu_l : ∀ x t : ℝ, 0 < t → x < x₀ + σ * t → u x t = u_l)
    (hu_r : ∀ x t : ℝ, 0 < t → x₀ + σ * t < x → u x t = u_r) :
    IsIntegralSolution F g u ↔ F u_l - F u_r = σ * (u_l - u_r) := by
  sorry

end PDEBase.Hyperbolic
