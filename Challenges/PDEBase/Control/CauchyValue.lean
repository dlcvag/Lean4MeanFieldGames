/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue

/-!
# Challenge: dynamic programming for the value function of the Cauchy problem

Targets from `PDEBase.Control.CauchyValue`, for Theorem 2.24 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 764–770). Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

/-- At `t = 0`, `cauchyValue L u₀ x 0 = u₀ x`. -/
theorem cauchyValue_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyValue L u₀ x 0 = u₀ x := by
  sorry

/-- **Theorem 2.24 (Dynamic Programming Principle)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `CauchyDPP`, `chapter2-HJ.tex`, lines 764–770; proof lines 774–814):

For every `x ∈ ℝⁿ` and `0 ≤ s ≤ t`, if `L` and `u₀` are bounded below, then
`u(x, t) = inf { ∫_s^t L(γ(τ), γ'(τ)) dτ + u(γ(s), s) : γ(t) = x, γ' admissible on [0, t] }`. -/
theorem cauchyValue_dpp {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {cL m₀ : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hu₀_lb : ∀ z, m₀ ≤ u₀ z)
    (x : EuclideanSpace ℝ (Fin n)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cauchyValue L u₀ x t =
      sInf {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω ∧
        r = (∫ τ in s..t, L (path x t ω τ) (ω τ)) +
            cauchyValue L u₀ (path x t ω s) s} := by
  sorry

end PDEBase.Control

end
