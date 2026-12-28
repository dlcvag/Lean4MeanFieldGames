/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: convexity along linear quantile geodesics on the circle

Targets from `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`: the perspective representation
`∫₀¹ U(m) dx = ∫₀¹ V₀(X') da`, `V₀''(s) = s⁻³ U''(1/s)`, geodesic convexity of
`τ ↦ ∫₀¹ V₀(X_τ') da` for convex `U`, and of `τ ↦ ∫₀¹ (∂ₐᵏ X_τ)² da`. The statements are those
proved, with `sorry` for their proofs.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Interval

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **Perspective representation.** For a `C¹` lift `X(a + 1) = X(a) + 1` and a continuous
`1`-periodic positive density `m` with `m(X(a)) X'(a) = 1`,
`∫₀¹ U(m(x)) dx = ∫₀¹ V₀(X'(a)) da` for `U` continuous on `(0, ∞)`. -/
theorem integral_comp_density_eq_integral_volumePerspective {U m X : ℝ → ℝ}
    (hX : ContDiff ℝ 1 X) (hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)
    (hm_cont : Continuous m) (hm_per : Function.Periodic m 1)
    (hm_pos : ∀ x : ℝ, 0 < m x)
    (hjac : ∀ a : ℝ, m (X a) * deriv X a = 1)
    (hU_cont : ContinuousOn U (Ioi 0)) :
    ∫ x in (0 : ℝ)..1, U (m x) = ∫ a in (0 : ℝ)..1, (fun s : ℝ ↦ s * U (1 / s)) (deriv X a) := by
  sorry

/-- **Second derivative of the perspective.** `V₀''(s) = s⁻³ U''(1/s)` for `U` of class `C²` on
`(0, ∞)` and `s > 0`. -/
theorem deriv2_volumePerspective {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    deriv (deriv ((fun s : ℝ ↦ s * U (1 / s)))) s = s ^ (-3 : ℤ) * deriv (deriv U) (1 / s) := by
  sorry

/-- **Geodesic convexity of the perspective energy.** Along `X_τ = (1 - τ) X₀ + τ X₁` with
`X₀' > 0`, `X₁' > 0` and `U` of class `C²` with `U'' ≥ 0` on `(0, ∞)`, the function
`E(τ) = ∫₀¹ V₀(X_τ'(a)) da` has second derivative
`∫₀¹ V₀''(X_τ'(a)) (X₁'(a) - X₀'(a))² da` on `(0, 1)` and is convex on `[0, 1]`. -/
theorem volumePerspective_geodesic_convex {U X₀ X₁ : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioi 0))
    (hU_conv : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ deriv (deriv U) s)
    (hX₀ : ContDiff ℝ 2 X₀) (hX₁ : ContDiff ℝ 2 X₁)
    (hX₀_pos : ∀ a : ℝ, 0 < deriv X₀ a) (hX₁_pos : ∀ a : ℝ, 0 < deriv X₁ a) :
    let E : ℝ → ℝ := fun τ ↦
      ∫ a in (0 : ℝ)..1, (fun s : ℝ ↦ s * U (1 / s)) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a)
    (∀ τ ∈ Ioo (0 : ℝ) 1,
      deriv (deriv E) τ =
        ∫ a in (0 : ℝ)..1,
          deriv (deriv ((fun s : ℝ ↦ s * U (1 / s)))) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a) *
            (deriv X₁ a - deriv X₀ a) ^ 2) ∧
    ConvexOn ℝ (Icc (0 : ℝ) 1) E := by
  sorry

/-- **Geodesic convexity of `E_k = ∫₀¹ (∂ₐᵏ X)² da`.** Along `X_τ = (1 - τ) X₀ + τ X₁` with `X₀`,
`X₁` of class `C^k`, `E_k(X_τ)` is convex in `τ` on `ℝ`, with constant second derivative
`2 ∫₀¹ (∂ₐᵏ X₁ - ∂ₐᵏ X₀)² da`. -/
theorem geodesic_iteratedDeriv_sq_convexOn {k : ℕ} {X₀ X₁ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ k X₀) (hX₁ : ContDiff ℝ k X₁) :
    let Ek : ℝ → ℝ := fun τ ↦
      ∫ a in (0 : ℝ)..1, (iteratedDeriv k (fun b ↦ (1 - τ) * X₀ b + τ * X₁ b) a) ^ 2
    (∀ τ : ℝ,
      deriv (deriv Ek) τ =
        2 * ∫ a in (0 : ℝ)..1, (iteratedDeriv k X₁ a - iteratedDeriv k X₀ a) ^ 2) ∧
    ConvexOn ℝ univ Ek := by
  sorry

end PDEBase.FokkerPlanck
