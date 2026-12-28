/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the push-forward by a flow solves the transport equation

Target from `PDEBase.FokkerPlanck.TransportPushforward`: Proposition 1.2 (printed p. 11) of
Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The
statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **GPV Proposition 1.2 (printed p. 11): Push-forward by a flow solves the transport equation.**

For a probability measure `m₀` on `ℝ^d`, a continuous vector field `b : ℝ^d × ℝ → ℝ^d`, and a flow
`Φ : ℝ → ℝ^d → ℝ^d` solving `∂_t Φ(t, x) = b(Φ(t, x), t)` with `Φ(0, x) = x` and `Φ(t, ·)`
continuous for every `t`, the push-forward measure `m_t = Φ_t # m₀` satisfies:
1. `m 0 = m₀`, and `m t` is a probability measure for every `t`.
2. Weak continuity: `t ↦ ∫ ψ dm_t` is continuous for every bounded continuous `ψ : ℝ^d → ℝ`.
3. Differential form of the transport equation: for every `φ ∈ C¹(ℝ^d × ℝ)` supported in `K × ℝ`
   for some compact `K ⊆ ℝ^d`, both `φ(·, t)` and `∂_t φ(·, t) + D_x φ(·, t)(b(·, t))` are
   integrable with respect to `m t`, and
   `d/dt ∫ φ(x, t) dm_t = ∫ (∂_t φ(x, t) + D_x φ(x, t)(b(x, t))) dm_t`.
4. Distributional form (GPV (1.17)): if additionally `φ(·, T) = 0`, then
   `- ∫₀ᵀ ∫ (∂_t φ(x, t) + D_x φ(x, t)(b(x, t))) dm_t dt = ∫ φ(x, 0) dm₀`.

In GPV Proposition 1.2, `b(x, t)` is assumed Lipschitz in `x` to guarantee the existence and
uniqueness of the flow `Φ_t` of (1.15); here `Φ` is taken as a hypothesis because the library's
global Cauchy–Lipschitz modules treat autonomous vector fields. -/
theorem transport_pushforward_solution {d : ℕ}
    {m₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m₀]
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hb_cont : Continuous (Function.uncurry b))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t)
    (hΦ_cont : ∀ t, Continuous (Φ t)) :
    let m : ℝ → Measure (EuclideanSpace ℝ (Fin d)) := fun t => m₀.map (Φ t)
    m 0 = m₀ ∧
      (∀ t, IsProbabilityMeasure (m t)) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
        Continuous (fun t => ∫ x, ψ x ∂(m t))) ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t, ∀ x ∉ K, φ x t = 0) →
        ∀ t : ℝ,
          Integrable (fun x => φ x t) (m t) ∧
          Integrable (fun x =>
            deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) (m t) ∧
          HasDerivAt (fun s => ∫ x, φ x s ∂(m s))
            (∫ x, (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) t) ∧
      (∀ T : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t, ∀ x ∉ K, φ x t = 0) →
        (∀ x, φ x T = 0) →
        -(∫ t in (0 : ℝ)..T, ∫ x,
          (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) =
          ∫ x, φ x 0 ∂m₀) := by
  sorry

end PDEBase.FokkerPlanck

end
