/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: periodic mass coordinates for a smooth continuity equation on the circle

Targets from `PDEBase.FokkerPlanck.PeriodicMassCoordinates`: existence of a smooth mass-coordinate
lift `X(t, a)` for a smooth, positive, `1`-periodic solution of `∂ₜ m + ∂ₓ(m v) = 0` of unit mass,
the dictionary between `m, v` and the specific volume `∂ₐ X`, and the time invariance of
`m(t, X) ∂ₐ X`. The statements are those proved, with `sorry` for their proofs.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Interval

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **Periodic mass coordinates.** Let `m > 0` and `v` be `C^∞` on `I × ℝ` (`I` an open interval),
`1`-periodic in `x`, with `∫₀¹ m(t, ·) = 1` and `∂ₜ m + ∂ₓ(m v) = 0`. Then there is a `C^∞` map
`X(t, a)`, strictly increasing in `a`, with `X(t, a + 1) = X(t, a) + 1`, `m(t, X) ∂ₐ X = 1`,
`∂ₜ X = v(t, X)`, and `∫₀^{X(t,a)} m(t, x) dx = a + ∫_{t₀}^t m(τ, 0) v(τ, 0) dτ`. -/
theorem exists_periodic_mass_coordinates {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {m v : ℝ → ℝ → ℝ}
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)
    (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hm_mass : ∀ t ∈ I, ∫ x in (0 : ℝ)..1, m t x = 1)
    (hCE : ∀ t ∈ I, ∀ x,
      deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0) :
    ∃ X : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ a, X t (a + 1) = X t a + 1) ∧
      (∀ t ∈ I, ∀ a, 0 < deriv (X t) a) ∧
      (∀ t ∈ I, ∀ a, m t (X t a) * deriv (X t) a = 1) ∧
      (∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a)) ∧
      (∀ t ∈ I, ∀ a, ∫ x in (0 : ℝ)..X t a, m t x =
        a + ∫ τ in t₀..t, m τ 0 * v τ 0) := by
  sorry

/-- **The mass-coordinate dictionary.** For a `C^∞` lift `X` with `X(t, a + 1) = X(t, a) + 1`,
`m(t, X) ∂ₐ X = 1` and `∂ₜ X = v(t, X)`, the specific volume `s = ∂ₐ X` and the Lagrangian
velocity `w = v(t, X)` are `1`-periodic in `a`, `∂ₜ s = ∂ₐ w`, `m(t, X) = s⁻¹`, and
`∫₀¹ φ(x) m(t, x) dx = ∫₀¹ φ(X(t, a)) da` for continuous `1`-periodic `φ`. -/
theorem periodic_mass_coordinates_dictionary {I : Set ℝ} (hI : IsOpen I)
    {m v X : ℝ → ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ))
    (hm_cont : ContinuousOn (Function.uncurry m) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)
    (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
    (hX_lift : ∀ t ∈ I, ∀ a, X t (a + 1) = X t a + 1)
    (hX_jac : ∀ t ∈ I, ∀ a, m t (X t a) * deriv (X t) a = 1)
    (hX_vel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a)) :
    (∀ t ∈ I, Function.Periodic (deriv (X t)) 1) ∧
      (∀ t ∈ I, Function.Periodic (fun a ↦ v t (X t a)) 1) ∧
      (∀ t ∈ I, ∀ a, deriv (fun τ ↦ deriv (X τ) a) t = deriv (fun b ↦ v t (X t b)) a) ∧
      (∀ t ∈ I, ∀ a, m t (X t a) = (deriv (X t) a)⁻¹) ∧
      (∀ t ∈ I, ∀ φ : ℝ → ℝ, Continuous φ → Function.Periodic φ 1 →
        ∫ x in (0 : ℝ)..1, φ x * m t x = ∫ a in (0 : ℝ)..1, φ (X t a)) := by
  sorry

/-- **Time invariance of the Jacobian-weighted density.** If `m`, `v`, `X` are `C²` on `I × ℝ`,
`∂ₜ m + ∂ₓ(m v) = 0` and `∂ₜ X = v(t, X)`, then `∂ₜ [m(t, X(t, a)) ∂ₐ X(t, a)] = 0`. -/
theorem mass_mul_jacobian_time_deriv_eq_zero {I : Set ℝ} (hI : IsOpen I)
    {m v X : ℝ → ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))
    (hX : ContDiffOn ℝ 2 (Function.uncurry X) (I ×ˢ univ))
    (hCE : ∀ t ∈ I, ∀ x,
      deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0)
    (hvel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a))
    {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    deriv (fun τ ↦ m τ (X τ a) * deriv (X τ) a) t = 0 := by
  sorry

end PDEBase.FokkerPlanck
