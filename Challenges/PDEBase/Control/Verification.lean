/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Classical verification theorem for deterministic optimal control

Target statements for `PDEBase.Control.Verification`: the signed Legendre maximizer identity,
the subsolution action lower bound, and the classical verification theorem on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`.
-/

open MeasureTheory

namespace PDEBase.Control

/-- Characterization of an attained maximizer in the signed Legendre transform: if
`-⟪q, v⟫ - L(v) ≤ H(q)` for all `q, v`, equality holds at `(p, vStar)`, and `H` is
differentiable at `p`, then `vStar = -∇H(p)` and `L(-∇H(p)) = ⟪p, ∇H(p)⟫ - H(p)`. -/
theorem legendre_maximizer_eq_neg_gradient {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → ℝ}
    {p vStar : EuclideanSpace ℝ (Fin d)}
    (hH_le : ∀ q v : EuclideanSpace ℝ (Fin d), -inner ℝ q v - L v ≤ H q)
    (hH_att : -inner ℝ p vStar - L vStar = H p)
    (hH_diff : DifferentiableAt ℝ H p) :
    vStar = -gradient H p ∧
      L (-gradient H p) = inner ℝ p (gradient H p) - H p := by
  sorry

/-- Lower-bound inequality in the classical verification theorem for subsolutions: if
`u ∈ C¹(ℝᵈ × [t₀, T])` satisfies `-∂_t u + H(x, D_x u, s) ≤ 0` and `u(x, T) ≤ u_T(x)`, and
`-⟪p, v⟫ - L(x, v, s) ≤ H(x, p, s)`, then `u(x₀, t)` bounds the Bolza action from below along
every `C¹` trajectory `x` on `[t, T]` with continuous velocity `v` and `x(t) = x₀`. -/
theorem verification_subsolution_action_le {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
        L q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
    (hH_le : ∀ x p v : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -inner ℝ p v - L x v s ≤ H x p s)
    (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
    (hu_sub : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s +
        H x (gradient (fun y => u (y, s)) x) s ≤ 0)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin d), u (x, T) ≤ uT x)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Icc t₀ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_init : x t = x₀)
    (hv_cont : ContinuousOn v (Set.Icc t T))
    (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
    u (x₀, t) ≤ (∫ s in t..T, L (x s) (v s) s) + uT (x T) := by
  sorry

/-- Classical verification theorem for deterministic optimal control: if `u ∈ C¹(ℝᵈ × [t₀, T])`
solves `-∂_t u + H(x, D_x u, s) = 0` with `u(x, T) = u_T(x)`, where `H` is the signed Legendre
transform of `L` with attained maximizer and differentiable momentum dependence, then along any
`C¹` feedback trajectory `(xStar, vStar)` with `xStar(t) = x₀` and
`vStar(s) = -D_p H(xStar(s), D_x u(xStar(s), s), s)`, `u(x₀, t)` equals the cost of
`(xStar, vStar)`, `vStar` minimizes the action functional over all `C¹` trajectories with
continuous controls, and `u(x₀, t)` is the least element (hence the `sInf`) of the admissible
costs. -/
theorem verification_theorem {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
        L q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
    (hH_le : ∀ x p v : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -inner ℝ p v - L x v s ≤ H x p s)
    (hH_att : ∀ x p : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      ∃ v : EuclideanSpace ℝ (Fin d), -inner ℝ p v - L x v s = H x p s)
    (hH_diff : ∀ x p : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      DifferentiableAt ℝ (fun q => H x q s) p)
    (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
    (hu_hj : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s +
        H x (gradient (fun y => u (y, s)) x) s = 0)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin d), u (x, T) = uT x)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Icc t₀ T)
    {xStar vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hxStar_init : xStar t = x₀)
    (hvStar_cont : ContinuousOn vStar (Set.Icc t T))
    (hxStar_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt xStar (vStar s) (Set.Icc t T) s)
    (hvStar_fb : ∀ s ∈ Set.Icc t T,
      vStar s =
        -gradient (fun q => H (xStar s) q s) (gradient (fun y => u (y, s)) (xStar s))) :
    u (x₀, t) = (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ∧
      (∀ x v : ℝ → EuclideanSpace ℝ (Fin d),
        x t = x₀ →
        ContinuousOn v (Set.Icc t T) →
        (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) →
        (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ≤
          (∫ s in t..T, L (x s) (v s) s) + uT (x T)) ∧
      IsLeast
        { J : ℝ | ∃ x v : ℝ → EuclideanSpace ℝ (Fin d),
          x t = x₀ ∧ ContinuousOn v (Set.Icc t T) ∧
            (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
            J = (∫ s in t..T, L (x s) (v s) s) + uT (x T) }
        (u (x₀, t)) ∧
      u (x₀, t) =
        sInf { J : ℝ | ∃ x v : ℝ → EuclideanSpace ℝ (Fin d),
          x t = x₀ ∧ ContinuousOn v (Set.Icc t T) ∧
            (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
            J = (∫ s in t..T, L (x s) (v s) s) + uT (x T) } := by
  sorry

end PDEBase.Control
