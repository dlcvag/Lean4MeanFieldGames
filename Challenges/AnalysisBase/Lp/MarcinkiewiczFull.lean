/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The Marcinkiewicz Interpolation Theorem

Independent challenge statements for `AnalysisBase.Lp.MarcinkiewiczFull`: Folland's
Theorem 6.28 in full, with two measure spaces, off-diagonal weak types `(pⱼ, qⱼ)` with
`pⱼ ≤ qⱼ` and `q₀ ≠ q₁`, the endpoints `pⱼ = qⱼ = ∞` and `qⱼ = ∞`, and the two explicit
constants printed in Folland's proof.

Folland's weak `Lq` quasi-norm `[g]_q = sup_{α > 0} α λ_g(α) ^ (1 / q)` is written inline as
`⨆ s : ℝ≥0∞, s * ν {y | s < ‖g y‖ₑ} ^ (1 / q.toReal)`, for `q < ∞`; weak type `(p, ∞)` means
strong type `(p, ∞)`, as in Folland. The operator `T` is given on all functions, and every
hypothesis on it is asked only on `L^{p₀}(μ) + L^{p₁}(μ)`, Folland's domain.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- **The Marcinkiewicz interpolation theorem** (Folland, Theorem 6.28, p. 203).

Let `p₀, p₁, q₀, q₁ ∈ [1, ∞]` with `pⱼ ≤ qⱼ` and `q₀ ≠ q₁`, and let `C₀, C₁ > 0`. There are
constants `B t`, depending only on these and on `t ∈ (0, 1)`, such that every sublinear map `T`
from `L^{p₀}(μ) + L^{p₁}(μ)` to measurable functions on `Y` of weak types `(pⱼ, qⱼ)` with
constants `Cⱼ` is of strong type `(p, q)` with `‖T f‖_q ≤ B t ‖f‖_p`, where
`1 / p = (1 - t) / p₀ + t / p₁` and `1 / q = (1 - t) / q₀ + t / q₁`. Moreover, as `p → pⱼ`
(`t → 0` for `j = 0`, `t → 1` for `j = 1`), `B t |p - pⱼ|` stays bounded if `pⱼ < ∞`, and
`B t` stays bounded if `pⱼ = ∞`. -/
theorem marcinkiewicz_interpolation_theorem
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hq₀₁ : q₀ ≠ q₁) {C₀ C₁ : ℝ≥0} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ B : ℝ → ℝ≥0,
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ p q : ℝ≥0∞,
        p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
        q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹ →
        ∀ {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
          (μ : Measure X) (ν : Measure Y) (T : (X → 𝕜) → (Y → 𝕜)),
          (∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
            AEStronglyMeasurable (T (f₀ + f₁)) ν) →
          (∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → MemLp g₀ p₀ μ →
            MemLp g₁ p₁ μ →
            ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤ ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖) →
          (∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → ∀ c : ℝ, 0 < c →
            ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖) →
          (∀ ⦃g : X → 𝕜⦄, MemLp g p₀ μ →
            (q₀ ≠ ∞ → (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀.toReal)) ≤
              C₀ * eLpNorm g p₀ μ) ∧
            (q₀ = ∞ → eLpNorm (T g) ∞ ν ≤ C₀ * eLpNorm g p₀ μ)) →
          (∀ ⦃g : X → 𝕜⦄, MemLp g p₁ μ →
            (q₁ ≠ ∞ → (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁.toReal)) ≤
              C₁ * eLpNorm g p₁ μ) ∧
            (q₁ = ∞ → eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g p₁ μ)) →
          ∀ ⦃f : X → 𝕜⦄, MemLp f p μ →
            MemLp (T f) q ν ∧ eLpNorm (T f) q ν ≤ B t * eLpNorm f p μ) ∧
      (p₀ ≠ ∞ → ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : ℝ≥0∞,
        p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
        (B t : ℝ) * |p.toReal - p₀.toReal| ≤ M) ∧
      (p₀ = ∞ → ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), (B t : ℝ) ≤ M) ∧
      (p₁ ≠ ∞ → ∃ M : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ p : ℝ≥0∞,
        p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
        (B t : ℝ) * |p.toReal - p₁.toReal| ≤ M) ∧
      (p₁ = ∞ → ∃ M : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), (B t : ℝ) ≤ M) := by
  sorry

/-- **The Marcinkiewicz constant for finite `q₀, q₁`** (Folland, proof of Theorem 6.28,
pp. 203–205). If `q₀, q₁ < ∞`, the constant of Theorem 6.28 may be taken to be Folland's
`B = 2 q ^ (1 / q) [Σⱼ Cⱼ ^ qⱼ (pⱼ / p) ^ (qⱼ / pⱼ) |q - qⱼ| ⁻¹] ^ (1 / q)`, printed on p. 205. -/
theorem marcinkiewicz_interpolation_bound
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hq₀ : q₀ ≠ ∞) (hq₁ : q₁ ≠ ∞) (hq₀₁ : q₀ ≠ q₁) {C₀ C₁ : ℝ≥0} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹)
    {T : (X → 𝕜) → (Y → 𝕜)}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → MemLp g₀ p₀ μ →
      MemLp g₁ p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤ ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → ∀ c : ℝ, 0 < c →
      ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g p₀ μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀.toReal)) ≤ C₀ * eLpNorm g p₀ μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g p₁ μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁.toReal)) ≤ C₁ * eLpNorm g p₁ μ)
    {f : X → 𝕜} (hf : MemLp f p μ) :
    MemLp (T f) q ν ∧
      eLpNorm (T f) q ν ≤
        ENNReal.ofReal (2 * (q.toReal *
          ((C₀ : ℝ) ^ q₀.toReal * (p₀.toReal / p.toReal) ^ (q₀.toReal / p₀.toReal) /
              |q.toReal - q₀.toReal| +
            (C₁ : ℝ) ^ q₁.toReal * (p₁.toReal / p.toReal) ^ (q₁.toReal / p₁.toReal) /
              |q.toReal - q₁.toReal|)) ^ (1 / q.toReal)) *
          eLpNorm f p μ := by
  sorry

/-- **The Marcinkiewicz constant for `p₁ = q₁ = ∞`** (Folland, proof of Theorem 6.28, Case I,
p. 205). If `p₁ = q₁ = ∞`, so that `p₀ ≤ q₀ < ∞`, and `T` is bounded on `L^∞` with constant
`C₁`, the constant of Theorem 6.28 may be taken to be
`2 (q C₀ ^ q₀ C₁ ^ (q - q₀) (p₀ / p) ^ (q₀ / p₀) / (q - q₀)) ^ (1 / q)`. Here the bound is
homogeneous of degree one in `f` without rescaling, so `T` need not be positively homogeneous. -/
theorem marcinkiewicz_interpolation_bound_top
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p₀ q₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀) (hq₀ : q₀ ≠ ∞)
    {C₀ C₁ : ℝ≥0} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹) (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹)
    {T : (X → 𝕜) → (Y → 𝕜)}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ ∞ μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ ∞ μ → MemLp g₀ p₀ μ →
      MemLp g₁ ∞ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤ ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g p₀ μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀.toReal)) ≤ C₀ * eLpNorm g p₀ μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g ∞ μ → eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g ∞ μ)
    {f : X → 𝕜} (hf : MemLp f p μ) :
    MemLp (T f) q ν ∧
      eLpNorm (T f) q ν ≤
        ENNReal.ofReal (2 * (q.toReal * (C₀ : ℝ) ^ q₀.toReal * (C₁ : ℝ) ^ (q.toReal - q₀.toReal) *
          (p₀.toReal / p.toReal) ^ (q₀.toReal / p₀.toReal) / (q.toReal - q₀.toReal)) ^
            (1 / q.toReal)) *
          eLpNorm f p μ := by
  sorry

end AnalysisBase.Lp
