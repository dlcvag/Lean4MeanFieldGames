/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: front propagation at constant speed

Targets from `PDEBase.HamiltonJacobi.FrontPropagation`, for Corollary 2.29 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 1036–1042). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Corollary 2.29, existence and viscosity solution property** (`coro:Front`, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1036–1042, for
`C-Front` at lines 976–988):

For constant speed `α > 0` and bounded uniformly continuous `u₀ : ℝ^d → ℝ`, the ball-minimum
function `u(t, x) = min { u₀(y) : y ∈ closedBall x (α * t) }` attains its minimum on every closed
ball (`t ≥ 0`), satisfies `u(0, x) = u₀(x)`, is bounded and uniformly continuous on
`[0, ∞) × ℝ^d`, and is a viscosity solution of `∂_t u + α ‖D_x u‖ = 0` on `(0, ∞) × ℝ^d`. -/
theorem frontPropagation_ball_isViscositySolution {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hu₀_uc : UniformContinuous u₀) :
    let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q => sInf (u₀ '' Metric.closedBall q.2 (α * q.1))
    (∀ t ≥ 0, ∀ x, ∃ y ∈ Metric.closedBall x (α * t), u (t, x) = u₀ y) ∧
    (∀ x, u (0, x) = u₀ x) ∧
    Bornology.IsBounded (u '' (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
    UniformContinuousOn u (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    IsViscositySolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) u := by
  sorry

/-- **Corollary 2.29, uniqueness** (`coro:Front`, Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1036–1042):

If `v : ℝ × ℝ^d → ℝ` is a viscosity solution of `∂_t v + α ‖D_x v‖ = 0` on `(0, ∞) × ℝ^d` with
`v(0, ·) = u₀` that is bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, then
`v(t, x) = min { u₀(y) : y ∈ closedBall x (α * t) }` for all `t ≥ 0` and `x ∈ ℝ^d`. -/
theorem frontPropagation_ball_unique {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hu₀_uc : UniformContinuous u₀)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (v '' (Set.Icc (0 : ℝ) T ×ˢ Set.univ)))
    (hv_uc : ∀ T > 0, UniformContinuousOn v (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hv_sol : IsViscositySolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) v)
    (hv_init : ∀ x, v (0, x) = u₀ x) :
    ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      v (t, x) = sInf (u₀ '' Metric.closedBall x (α * t)) := by
  sorry

end PDEBase.HamiltonJacobi

end
