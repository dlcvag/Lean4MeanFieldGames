/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Elementary inequalities for MFG regularity theory

Logarithmic density `L^p` bounds, concavity of `(log z)^p`, Jensen sublevel bounds,
iterated Hölder interpolation for density powers, and weighted ratio-density `L^p` bounds.
The logarithmic split bound uses lower integrals and includes `p = 1`; the weighted
ratio-density bounds include `p = 1` and `r = 1`. These endpoints extend the source.
-/

open MeasureTheory Set Filter

namespace AnalysisBase.Lp

/-- Logarithmic split bound in `ℝ≥0∞` for `p ≥ 1`, with no log-integrability premise. -/
theorem exists_integral_abs_log_rpow_le {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (μ : Measure α) (m : α → ℝ),
      Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      ∫⁻ x, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ ≤
        ENNReal.ofReal C + ENNReal.ofReal C *
          ∫⁻ x in {x | m x ≤ 1}, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ := by
  sorry

theorem concaveOn_Ici_log_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Set.Ici (Real.exp (p - 1))) (fun z => (Real.log z) ^ p) := by
  sorry

theorem exists_pos_concaveOn_log_rpow {p : ℝ} (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧
      ConcaveOn ℝ {z : ℝ | z > 1 / A} (fun z => (Real.log z) ^ p) := by
  sorry

theorem exists_setIntegral_log_inv_rpow_le {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp : 1 < p) :
    ∃ C > 0, ∀ (μ : Measure α) [IsProbabilityMeasure μ] (m : α → ℝ),
      Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      Integrable (fun x => 1 / m x) μ →
      IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) {x | m x ≤ 1} μ ∧
        ∫ x in {x | m x ≤ 1}, (Real.log (1 / m x)) ^ p ∂μ ≤
          C + C * (Real.log (∫ x, (1 / m x) ∂μ)) ^ p := by
  sorry

theorem exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le {α : Type*}
    [MeasurableSpace α] {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (μ : Measure α) [IsProbabilityMeasure μ] (m : α → ℝ) (D γ : ℝ),
      0 ≤ D → 1 < γ → Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      Integrable (fun x => 1 / m x) μ →
      Real.log (∫ x, (1 / m x) ∂μ) ≤ K + K * D ^ (2 * (γ - 1)) →
      IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) {x | m x ≤ 1} μ ∧
        ∫ x in {x | m x ≤ 1}, (Real.log (1 / m x)) ^ p ∂μ ≤
          C + C * D ^ (2 * p * (γ - 1)) := by
  sorry

theorem integral_rpow_mul_le_rpow_mul_rpow_of_kappa {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β q : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    (hq1 : 1 < q) (hqd : q < d / (d - 2)) {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ) :
    let s := 2 * d / (d - 2)
    let κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2))
    Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
      (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
        (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := by
  sorry

theorem integral_rpow_mul_le_of_sobolev_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β q C_S G : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    (hq1 : 1 < q) (hqd : q < d / (d - 2)) (hCS : 0 < C_S) (hG : 0 ≤ G)
    {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ)
    (hsob : (∫ x, m x ^ ((2 * d / (d - 2)) * (θ * β) / 2) ∂μ) ^
        (2 / (2 * d / (d - 2))) ≤ C_S * (1 + G)) :
    let κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2))
    Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
      (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
        C_S ^ (1 - κ) * (∫ x, m x ^ β ∂μ) ^ (θ * κ) * (1 + G ^ (1 - κ)) := by
  sorry

theorem integral_rpow_mul_le_rpow_mul_rpow_iterated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ) :
    let s := 2 * d / (d - 2)
    let κ := 2 / (d * (θ - 1) + 2)
    Integrable (fun x => m x ^ (θ * β)) μ ∧
      ∫ x, m x ^ (θ * β) ∂μ ≤
        (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := by
  sorry

/-- Weighted Hölder bound, including `p = 1` and `r = 1`. -/
theorem integral_mul_rpow_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      ∫ x, (θ x * m x) ^ q ∂μ ≤
        (∫ x, θ x ^ p * m x ∂μ) ^ (q / p) * (∫ x, m x ^ r ∂μ) ^ (1 - q / p) := by
  sorry

/-- Weighted additive bound, including `p = 1` and `r = 1`. -/
theorem integral_mul_rpow_le_add_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      ∫ x, (θ x * m x) ^ q ∂μ ≤
        ∫ x, θ x ^ p * m x ∂μ + ∫ x, m x ^ r ∂μ := by
  sorry

end AnalysisBase.Lp
