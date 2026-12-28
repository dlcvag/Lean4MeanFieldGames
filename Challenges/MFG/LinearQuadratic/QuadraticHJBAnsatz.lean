/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the quadratic ansatz for the isotropic linear-quadratic Hamilton-Jacobi equation

Targets for `MFG.LinearQuadratic.QuadraticHJBAnsatz`. The function
`V(t, x) = ½ P(t) ‖x‖² + ⟪β(t), x⟫ + γ(t)` solves
`-∂ₜ V - ν Δ V + ½ ‖∇V‖² - ⟪∇V, v(t)⟫ - (c₂(t) ‖x‖² + ⟪c₁(t), x⟫ + c₀(t)) = 0` on
`[t₀, T] × ℝᵈ` if and only if `P' = P² - 2 c₂`, `β' = P β - P v - c₁` and
`γ' = ½ ‖β‖² - ⟪β, v⟫ - ν d P - c₀`. The Laplacian is the trace of the derivative of the gradient.
-/

open Set
open scoped RealInnerProductSpace

namespace MFG.LinearQuadratic

/-- Coefficient matching for the quadratic ansatz (`d > 0`). -/
theorem quadratic_hjb_iff {d : ℕ} (hd : 0 < d) {t₀ T ν : ℝ}
    {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hP : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ P t)
    (hβ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ γ t) :
    let V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x => (1 / 2 : ℝ) * P t * ‖x‖ ^ 2 + ⟪β t, x⟫ + γ t
    (∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => V s x) t
        - ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient (V t)) x).toLinearMap
        + (1 / 2 : ℝ) * ‖gradient (V t) x‖ ^ 2 - ⟪gradient (V t) x, v t⟫
        - (c₂ t * ‖x‖ ^ 2 + ⟪c₁ t, x⟫ + c₀ t) = 0) ↔
    ∀ t ∈ Icc t₀ T, deriv P t = P t ^ 2 - 2 * c₂ t ∧
      deriv β t = P t • β t - P t • v t - c₁ t ∧
      deriv γ t = (1 / 2 : ℝ) * ‖β t‖ ^ 2 - ⟪β t, v t⟫ - ν * d * P t - c₀ t := by
  sorry

/-- The ansatz vanishes at the terminal time exactly when its three coefficients do (`d > 0`). -/
theorem quadratic_value_terminal_iff {d : ℕ} (hd : 0 < d) {T : ℝ} {P γ : ℝ → ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)} :
    (∀ x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * P T * ‖x‖ ^ 2 + ⟪β T, x⟫ + γ T = 0) ↔
      P T = 0 ∧ β T = 0 ∧ γ T = 0 := by
  sorry

/-- Completion of squares for the Hamiltonian: `½ ‖a‖² + ⟪p, a⟫ = -½ ‖p‖² + ½ ‖a + p‖²`,
so `-½ ‖p‖²` is the minimum over `a`, attained only at `a = -p`. -/
theorem hamiltonian_completion_of_squares {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    (∀ a : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫ = -((1 / 2 : ℝ) * ‖p‖ ^ 2) + (1 / 2 : ℝ) * ‖a + p‖ ^ 2) ∧
    (∀ a : EuclideanSpace ℝ (Fin d), -((1 / 2 : ℝ) * ‖p‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫) ∧
    (∀ a : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫ = -((1 / 2 : ℝ) * ‖p‖ ^ 2) ↔ a = -p) := by
  sorry

/-- The quadratic `y ↦ ½ p ‖y‖² + ⟪b, y⟫ + g` is strictly convex for `p > 0` and strictly concave
for `p < 0`. -/
theorem quadratic_strict_convexity {d : ℕ} (p g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    (0 < p → StrictConvexOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)) ∧
    (p < 0 → StrictConcaveOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)) := by
  sorry

end MFG.LinearQuadratic
