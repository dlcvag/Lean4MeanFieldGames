/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MarcinkiewiczFullFinite
import AnalysisBase.Lp.MarcinkiewiczFullEndpoint

/-!
# Folland's full Marcinkiewicz interpolation theorem

This module assembles Folland's Theorem 6.28 on two arbitrary measure spaces, including
finite output exponents, infinite endpoints, and the equal-input-exponent case. The exact
case constants define a single function of the interpolation parameter, and scalar majorants
prove its endpoint bounds. The adaptations of `Marcinkiewicz.lean` used for layer cake and
distributions reside in `MarcinkiewiczFullTruncation.lean`; no code from
`MarcinkiewiczTop.lean` is adapted directly here.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- The finite-output estimate on the unit sphere, for ordered input exponents and
Folland's truncation exponent satisfying (6.32). -/
theorem marcinkiewiczFull_finite_unit
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p₀ p₁ q₀ q₁ p q σ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : 0 < q)
    (hk₀ : q - q₀ ≠ 0) (hk₁ : q - q₁ ≠ 0) (hσ : σ ≠ 0)
    (hsign₀ : 0 < q - q₀ ↔ 0 < σ) (hsign₁ : 0 < q - q₁ ↔ σ < 0)
    (hexp₀ : p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1)
    (hexp₁ : p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1)
    {C₀ C₁ : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm f (ENNReal.ofReal p) μ = 1) :
    eLpNorm (T f) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (2 * (q *
      ((C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
        (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q)) := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hp : 0 < p := hp₀0.trans hp₀p
  have hq₀ : 0 < q₀ := hp₀0.trans_le hpq₀
  have hq₁ : 0 < q₁ := hp₁0.trans_le hpq₁
  let N₀ := fun a : ℝ => eLpNorm (marcinkiewiczFull_gA (a ^ σ) f) (ENNReal.ofReal p₀) μ
  let N₁ := fun a : ℝ => eLpNorm (marcinkiewiczFull_hA (a ^ σ) f) (ENNReal.ofReal p₁) μ
  have hN₁ : AEMeasurable N₁ (volume.restrict (Ioi (0 : ℝ))) := by
    have hm := (marcinkiewiczFull_hA_norm_measurable hf.aestronglyMeasurable
      (ENNReal.ofReal p₁)).comp (measurable_id.pow_const σ)
    apply hm.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    simp only [Function.comp_apply, N₁, id_eq,
      max_eq_left (Real.rpow_pos_of_pos ha σ).le]
  have hTf := (marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁ zero_lt_one
    hT_meas hT_add hf).1
  have hlevel (a : ℝ) (ha : 0 < a) : ν {y | 2 * a < ‖T f y‖} ≤
      ((C₀ : ℝ≥0∞) * N₀ a / ENNReal.ofReal a) ^ q₀ +
        ((C₁ : ℝ≥0∞) * N₁ a / ENNReal.ofReal a) ^ q₁ := by
    have hA : 0 < a ^ σ := Real.rpow_pos_of_pos ha σ
    have hdec := marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁ hA hT_meas hT_add hf
    exact (marcinkiewiczFull_distribution_add_le hdec.2.2.2 a).trans
      (add_le_add
        (marcinkiewiczFull_distribution_le hq₀
          (hT₀ (memLp_marcinkiewiczFull_gA hA hp₀0 hp₀p hf)) ha)
        (marcinkiewiczFull_distribution_le hq₁
          (hT₁ (memLp_marcinkiewiczFull_hA hA hp hpp₁ hf)) ha))
  have hm₀ : (∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₀ - 1) * N₀ a ^ q₀) ≤
      ENNReal.ofReal ((p₀ / p) ^ (q₀ / p₀) / |q - q₀|) := by
    simpa only [hnorm, ENNReal.one_rpow, mul_one] using
      marcinkiewiczFull_gA_moment_bound_sigma hf.aestronglyMeasurable hp₀ hpq₀ hp
        hk₀ hσ hsign₀ hexp₀
  have hm₁ : (∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₁ - 1) * N₁ a ^ q₁) ≤
      ENNReal.ofReal ((p₁ / p) ^ (q₁ / p₁) / |q - q₁|) := by
    simpa only [hnorm, ENNReal.one_rpow, mul_one] using
      marcinkiewiczFull_hA_moment_bound_sigma hf.aestronglyMeasurable hp₁ hpq₁ hp
        hk₁ hσ hsign₁ hexp₁
  have hpow := marcinkiewiczFull_norm_rpow_le_of_two_distributions hTf hq₀ hq₁ hq
    hN₁ hlevel hm₀ hm₁
  have hroot := marcinkiewiczFull_root_two_coefficients hq₀ hq₁ hq
    (by positivity) (by positivity) hpow
  simpa only [mul_div_assoc] using hroot

/-- Positive homogeneity extends the finite-output unit-sphere estimate to every input. -/
theorem marcinkiewiczFull_finite_real_sigma
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p₀ p₁ q₀ q₁ p q σ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : 0 < q)
    (hk₀ : q - q₀ ≠ 0) (hk₁ : q - q₁ ≠ 0) (hσ : σ ≠ 0)
    (hsign₀ : 0 < q - q₀ ↔ 0 < σ) (hsign₁ : 0 < q - q₁ ↔ σ < 0)
    (hexp₀ : p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1)
    (hexp₁ : p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1)
    {C₀ C₁ : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧
    eLpNorm (T f) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (2 * (q *
      ((C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
        (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp0 : 0 < p := hp₀0.trans hp₀p
  let B : ℝ≥0 := NNReal.mk (2 * (q *
    ((C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
      (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q)) (by positivity)
  have hresult := marcinkiewiczFull_bound_of_normalized (B := B)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (T := T)
    (fun {g} hg => (marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁ zero_lt_one
      hT_meas hT_add hg).1)
    (fun {g} hg c hc => by
      have hg₀ := memLp_marcinkiewiczFull_gA zero_lt_one hp₀0 hp₀p hg
      have hg₁ := memLp_marcinkiewiczFull_hA zero_lt_one hp0 hpp₁ hg
      simpa only [marcinkiewiczFull_gA_add_hA] using hT_smul hg₀ hg₁ c hc)
    (fun {g} hg hz => by
      have hgzero := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp hz
      have hg₀zero : eLpNorm g (ENNReal.ofReal p₀) μ = 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp₀0).ne').mpr hgzero
      have hg₀ : MemLp g (ENNReal.ofReal p₀) μ := by
        rw [memLp_iff, hg₀zero]
        exact ENNReal.zero_lt_top
      have hweak := hT₀ hg₀
      rw [hg₀zero, mul_zero] at hweak
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mpr
        (marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero (hp₀0.trans_le hpq₀) hweak))
    (fun {g} hg hgnorm => by
      rw [ENNReal.coe_nnreal_eq]
      exact marcinkiewiczFull_finite_unit hp₀ hp₁ hpq₀ hpq₁ hp₀p hpp₁ hq hk₀ hk₁ hσ
        hsign₀ hsign₁ hexp₀ hexp₁ hT_meas hT_add hT₀ hT₁ hg hgnorm) hf
  rw [ENNReal.coe_nnreal_eq B] at hresult
  simpa only [B, NNReal.coe_mk] using hresult

/-- Folland's finite-output bound when the input endpoints are strictly ordered. -/
theorem marcinkiewiczFull_finite_real_ordered
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p₀ p₁ q₀ q₁ p q : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hp₀₁ : p₀ < p₁) (hp : 0 < p) (hq : 0 < q) (hqq : q₀ ≠ q₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹)
    {C₀ C₁ : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧
    eLpNorm (T f) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (2 * (q *
      ((C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
        (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hbounds := marcinkiewiczFull_interpolation_real_mem_Ioo hp₀0 hp₁0 hp hp₀₁ ht hpi
  obtain ⟨hσ, hk₀, hk₁, hsign₀, hsign₁, hexp₀, hexp₁⟩ :=
    marcinkiewiczFull_sigma_properties hp₀0 (hp₀0.trans_le hpq₀) (hp₁0.trans_le hpq₁)
      hbounds.1 hbounds.2 hqq ht hpi hqi
  exact marcinkiewiczFull_finite_real_sigma hp₀ hp₁ hpq₀ hpq₁ hbounds.1 hbounds.2 hq
    hk₀ hk₁ hσ hsign₀ hsign₁ hexp₀ hexp₁ hT_meas hT_add hT_smul hT₀ hT₁ hf

/-- The equal-input-exponent case of the finite estimate, using Folland's Exercise 42. -/
theorem marcinkiewiczFull_finite_real_equal
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p q₀ q₁ q : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 0 < q) (hqq : q₀ ≠ q₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹)
    {C₀ C₁ : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (T g) ν)
    (hT_smul : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p) μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • g) y‖ = c * ‖T g y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧ eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * ((C₀ : ℝ) ^ q₀ / |q - q₀| +
        (C₁ : ℝ) ^ q₁ / |q - q₁|)) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal p) μ := by
  let B : ℝ≥0 := NNReal.mk (2 * (q * ((C₀ : ℝ) ^ q₀ / |q - q₀| +
    (C₁ : ℝ) ^ q₁ / |q - q₁|)) ^ (1 / q)) (by positivity)
  have hunit {g : X → 𝕜} (hg : MemLp g (ENNReal.ofReal p) μ)
      (hgnorm : eLpNorm g (ENNReal.ofReal p) μ = 1) :
      eLpNorm (T g) (ENNReal.ofReal q) ν ≤ B := by
    have hw₀ := hT₀ hg
    have hw₁ := hT₁ hg
    rw [hgnorm, mul_one] at hw₀ hw₁
    rw [ENNReal.coe_nnreal_eq]
    rcases lt_or_gt_of_ne hqq with horder | horder
    · have hbounds := marcinkiewiczFull_interpolation_real_mem_Ioo hq₀ hq₁ hq horder ht hqi
      exact (marcinkiewiczFull_weak_intersection (hT_meas hg) hq₀
        hbounds.1 hbounds.2 hw₀ hw₁).2
    · have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
      have hqi' : q⁻¹ = (1 - (1 - t)) * q₁⁻¹ + (1 - t) * q₀⁻¹ := by
        rw [hqi]
        ring
      have hbounds := marcinkiewiczFull_interpolation_real_mem_Ioo hq₁ hq₀ hq horder ht' hqi'
      have h := (marcinkiewiczFull_weak_intersection (hT_meas hg) hq₁
        hbounds.1 hbounds.2 hw₁ hw₀).2
      simpa only [B, NNReal.coe_mk, add_comm] using h
  have hresult := marcinkiewiczFull_bound_of_normalized (B := B)
    (q := ENNReal.ofReal q) hT_meas hT_smul
    (fun {g} hg hz => by
      have hw := hT₀ hg
      rw [hz, mul_zero] at hw
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mpr
        (marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero hq₀ hw))
    (fun {g} hg hgnorm => hunit hg hgnorm) hf
  rw [ENNReal.coe_nnreal_eq B] at hresult
  simpa only [B, NNReal.coe_mk] using hresult

/-- The finite-output bound for every ordering of the two input exponents. -/
theorem marcinkiewiczFull_finite_real
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p₀ p₁ q₀ q₁ p q : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hp : 0 < p) (hq : 0 < q) (hqq : q₀ ≠ q₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹)
    {C₀ C₁ : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧
    eLpNorm (T f) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (2 * (q *
      ((C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
        (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  rcases lt_trichotomy p₀ p₁ with horder | heq | horder
  · exact marcinkiewiczFull_finite_real_ordered hp₀ hp₁ hpq₀ hpq₁ horder hp hq hqq ht
      hpi hqi hT_meas hT_add hT_smul hT₀ hT₁ hf
  · subst p₁
    have hpeq : p = p₀ := by
      apply inv_injective
      rw [hpi]
      ring
    subst p
    have hz : MemLp (0 : X → 𝕜) (ENNReal.ofReal p₀) μ := by simp [MemLp]
    have hresult := marcinkiewiczFull_finite_real_equal hp₀0 (hp₀0.trans_le hpq₀)
      (hp₀0.trans_le hpq₁) hq hqq ht hqi
      (fun {g} hg => by simpa only [add_zero] using hT_meas hg hz)
      (fun {g} hg c hc => by simpa only [add_zero] using hT_smul hg hz c hc)
      hT₀ hT₁ hf
    simpa only [div_self hp₀0.ne', Real.one_rpow, mul_one] using hresult
  · have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    have hpi' : p⁻¹ = (1 - (1 - t)) * p₁⁻¹ + (1 - t) * p₀⁻¹ := by
      rw [hpi]
      ring
    have hqi' : q⁻¹ = (1 - (1 - t)) * q₁⁻¹ + (1 - t) * q₀⁻¹ := by
      rw [hqi]
      ring
    have hresult := marcinkiewiczFull_finite_real_ordered hp₁ hp₀ hpq₁ hpq₀
      horder hp hq hqq.symm ht' hpi' hqi'
      (fun {g₀ g₁} hg₀ hg₁ => by simpa only [add_comm] using hT_meas hg₁ hg₀)
      (fun {f₀ f₁ g₀ g₁} hf₀ hf₁ hg₀ hg₁ => by simpa only [add_comm] using hT_add hf₁ hf₀ hg₁ hg₀)
      (fun {g₀ g₁} hg₀ hg₁ c hc => by simpa only [add_comm] using hT_smul hg₁ hg₀ c hc)
      hT₁ hT₀ hf
    simpa only [add_comm] using hresult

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
  have hp₀top : p₀ ≠ ∞ := (lt_of_le_of_lt hpq₀ (lt_top_iff_ne_top.mpr hq₀)).ne
  have hp₁top : p₁ ≠ ∞ := (lt_of_le_of_lt hpq₁ (lt_top_iff_ne_top.mpr hq₁)).ne
  have hp₀zero : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁zero : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hq₀zero : q₀ ≠ 0 := (zero_lt_one.trans_le (hp₀.trans hpq₀)).ne'
  have hq₁zero : q₁ ≠ 0 := (zero_lt_one.trans_le (hp₁.trans hpq₁)).ne'
  have hpr := marcinkiewiczFull_interpolation_toReal_pos hp₀ hp₁ (Or.inl hp₀top) ht hp
  have hqr := marcinkiewiczFull_interpolation_toReal_pos (hp₀.trans hpq₀) (hp₁.trans hpq₁)
    (Or.inl hq₀) ht hq
  have hptop : p ≠ ∞ := (ENNReal.toReal_pos_iff.mp hpr).2.ne
  have hqtop : q ≠ ∞ := (ENNReal.toReal_pos_iff.mp hqr).2.ne
  have hp₀r : 1 ≤ p₀.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hp₀top).mpr hp₀
  have hp₁r : 1 ≤ p₁.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hp₁top).mpr hp₁
  have hpq₀r := (ENNReal.toReal_le_toReal hp₀top hq₀).mpr hpq₀
  have hpq₁r := (ENNReal.toReal_le_toReal hp₁top hq₁).mpr hpq₁
  have hqqr : q₀.toReal ≠ q₁.toReal := by
    intro heq
    apply hq₀₁
    calc
      q₀ = ENNReal.ofReal q₀.toReal := (ENNReal.ofReal_toReal hq₀).symm
      _ = ENNReal.ofReal q₁.toReal := congrArg ENNReal.ofReal heq
      _ = q₁ := ENNReal.ofReal_toReal hq₁
  have hpi := marcinkiewiczFull_interpolation_toReal hp₀zero hp₁zero ⟨ht.1.le, ht.2.le⟩ hp
  have hqi := marcinkiewiczFull_interpolation_toReal hq₀zero hq₁zero ⟨ht.1.le, ht.2.le⟩ hq
  have hresult := marcinkiewiczFull_finite_real (μ := μ) (ν := ν) (T := T)
    hp₀r hp₁r hpq₀r hpq₁r hpr hqr hqqr ht hpi hqi
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_meas)
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_add)
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_smul)
    (by simpa only [ENNReal.ofReal_toReal hp₀top] using hT₀)
    (by simpa only [ENNReal.ofReal_toReal hp₁top] using hT₁)
    (by simpa only [ENNReal.ofReal_toReal hptop] using hf)
  simpa only [ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hqtop] using hresult

/-- The mixed finite-input bound with the second output exponent infinite, in all input orders. -/
theorem marcinkiewiczFull_top_output_real_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p q₀ q : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀)
    (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹)
    {C₀ C₁ : ℝ≥0} (hC₁ : 0 < C₁) {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤
        C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧ eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) *
        (p₀ / p) ^ (q₀ / p₀) * (p₁ / p) ^ ((q - q₀) / p₁) /
          (q - q₀)) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hq₀ : 0 < q₀ := hp₀0.trans_le hpq₀
  have hqgap : q₀ < q := by
    apply (inv_lt_inv₀ hq hq₀).mp
    rw [hqi]
    nlinarith [mul_pos ht.1 (inv_pos.mpr hq₀)]
  have hexp := marcinkiewiczFull_top_output_sigma_exponent hp₀0 hp₁0 hp hq₀ hq hpi hqi
  rcases lt_trichotomy p₀ p₁ with horder | heq | horder
  · have hbounds := marcinkiewiczFull_interpolation_real_mem_Ioo hp₀0 hp₁0 hp horder ht hpi
    exact marcinkiewiczFull_caseII_real_bound hp₀ hpq₀ hbounds.1 hbounds.2 hqgap hexp
      hC₁ hT_meas hT_add hT_smul hT₀ hT₁ hf
  · subst p₁
    have hpeq : p = p₀ := by
      apply inv_injective
      rw [hpi]
      ring
    subst p
    have hz : MemLp (0 : X → 𝕜) (ENNReal.ofReal p₀) μ := by simp [MemLp]
    let B : ℝ≥0 := NNReal.mk (2 *
      (q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) / (q - q₀)) ^ (1 / q)) (by positivity)
    have hresult := marcinkiewiczFull_bound_of_normalized (B := B)
      (p := ENNReal.ofReal p₀) (q := ENNReal.ofReal q) (T := T)
      (fun {g} hg => by simpa only [add_zero] using hT_meas hg hz)
      (fun {g} hg c hc => by simpa only [add_zero] using hT_smul hg hz c hc)
      (fun {g} hg hgzero => by
        have hw := hT₀ hg
        rw [hgzero, mul_zero] at hw
        exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mpr
          (marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero hq₀ hw))
      (fun {g} hg hgnorm => by
        have hmeas : AEStronglyMeasurable (T g) ν := by
          simpa only [add_zero] using hT_meas hg hz
        have hw₀ := hT₀ hg
        have hw₁ := hT₁ hg
        rw [hgnorm, mul_one] at hw₀ hw₁
        rw [ENNReal.coe_nnreal_eq B]
        exact (marcinkiewiczFull_weak_intersection_top hmeas hq₀ hqgap hw₀ hw₁).2) hf
    rw [ENNReal.coe_nnreal_eq B] at hresult
    simpa only [B, NNReal.coe_mk, div_self hp₀0.ne', Real.one_rpow, mul_one] using hresult
  · have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    have hpi' : p⁻¹ = (1 - (1 - t)) * p₁⁻¹ + (1 - t) * p₀⁻¹ := by
      rw [hpi]
      ring
    have hbounds := marcinkiewiczFull_interpolation_real_mem_Ioo hp₁0 hp₀0 hp horder ht' hpi'
    exact marcinkiewiczFull_caseIII_real_bound hp₁ hp₀ hpq₀ hbounds.1 hbounds.2 hqgap hexp
      hC₁
      (fun {g₀ g₁} hg₀ hg₁ => by simpa only [add_comm] using hT_meas hg₁ hg₀)
      (fun {f₀ f₁ g₀ g₁} hf₀ hf₁ hg₀ hg₁ => by
        simpa only [add_comm] using hT_add hf₁ hf₀ hg₁ hg₀)
      (fun {g₀ g₁} hg₀ hg₁ c hc => by simpa only [add_comm] using hT_smul hg₁ hg₀ c hc)
      hT₁ hT₀ hf

/-- The mixed-output estimate with finite extended-real input exponents. -/
theorem marcinkiewiczFull_top_output_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ q₀ p q : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀)
    (hp₁top : p₁ ≠ ∞) (hq₀top : q₀ ≠ ∞) {C₀ C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹)
    {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → MemLp g₀ p₀ μ → MemLp g₁ p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT_smul : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g p₀ μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀.toReal)) ≤ C₀ * eLpNorm g p₀ μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g p₁ μ → eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g p₁ μ)
    {f : X → 𝕜} (hf : MemLp f p μ) :
    MemLp (T f) q ν ∧ eLpNorm (T f) q ν ≤
      ENNReal.ofReal (2 * (q.toReal * (C₀ : ℝ) ^ q₀.toReal *
        (C₁ : ℝ) ^ (q.toReal - q₀.toReal) * (p₀.toReal / p.toReal) ^
        (q₀.toReal / p₀.toReal) * (p₁.toReal / p.toReal) ^
        ((q.toReal - q₀.toReal) / p₁.toReal) / (q.toReal - q₀.toReal)) ^
        (1 / q.toReal)) * eLpNorm f p μ := by
  have hp₀top : p₀ ≠ ∞ := (lt_of_le_of_lt hpq₀ (lt_top_iff_ne_top.mpr hq₀top)).ne
  have hp₀zero : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁zero : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hq₀zero : q₀ ≠ 0 := (zero_lt_one.trans_le (hp₀.trans hpq₀)).ne'
  have hp₀r : 1 ≤ p₀.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hp₀top).mpr hp₀
  have hp₁r : 1 ≤ p₁.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hp₁top).mpr hp₁
  have hpr := marcinkiewiczFull_interpolation_toReal_pos hp₀ hp₁ (Or.inl hp₀top) ht hp
  have hq₀r := ENNReal.toReal_pos hq₀zero hq₀top
  have hqr := hq₀r.trans (marcinkiewiczFull_top_toReal_lt hq₀r ht hq)
  have hptop : p ≠ ∞ := (ENNReal.toReal_pos_iff.mp hpr).2.ne
  have hqtop : q ≠ ∞ := (ENNReal.toReal_pos_iff.mp hqr).2.ne
  have hpi := marcinkiewiczFull_interpolation_toReal hp₀zero hp₁zero ⟨ht.1.le, ht.2.le⟩ hp
  have hqi : q.toReal⁻¹ = (1 - t) * q₀.toReal⁻¹ := by
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_pos.mpr ht.2).le] using congrArg ENNReal.toReal hq
  have hresult := marcinkiewiczFull_top_output_real_bound hp₀r hp₁r
    ((ENNReal.toReal_le_toReal hp₀top hq₀top).mpr hpq₀) hpr hqr ht hpi hqi hC₁
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_meas)
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_add)
    (by simpa only [ENNReal.ofReal_toReal hp₀top, ENNReal.ofReal_toReal hp₁top] using hT_smul)
    (by simpa only [ENNReal.ofReal_toReal hp₀top] using hT₀)
    (by simpa only [ENNReal.ofReal_toReal hp₁top] using hT₁)
    (by simpa only [ENNReal.ofReal_toReal hptop] using hf)
  simpa only [ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hqtop] using hresult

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
  classical
  let P (t : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹)⁻¹
  let Q (t : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹)⁻¹
  let I (a b : ℝ) (C D : ℝ≥0) (p q : ℝ) : ℝ :=
    2 * (q * (C : ℝ) ^ b * (D : ℝ) ^ (q - b) * (a / p) ^ (b / a) /
      (q - b)) ^ (1 / q)
  let M (a b c : ℝ) (C D : ℝ≥0) (p q : ℝ) : ℝ :=
    2 * (q * (C : ℝ) ^ c * (D : ℝ) ^ (q - c) * (a / p) ^ (c / a) *
      (b / p) ^ ((q - c) / b) / (q - c)) ^ (1 / q)
  let F (p q : ℝ) : ℝ := 2 * (q *
    ((C₀ : ℝ) ^ q₀.toReal * (p₀.toReal / p) ^ (q₀.toReal / p₀.toReal) /
      |q - q₀.toReal| + (C₁ : ℝ) ^ q₁.toReal *
      (p₁.toReal / p) ^ (q₁.toReal / p₁.toReal) / |q - q₁.toReal|)) ^ (1 / q)
  let A (p q : ℝ) : ℝ :=
    if p₀ = ∞ then I p₁.toReal q₁.toReal C₁ C₀ p q
    else if p₁ = ∞ then I p₀.toReal q₀.toReal C₀ C₁ p q
    else if q₀ = ∞ then M p₁.toReal p₀.toReal q₁.toReal C₁ C₀ p q
    else if q₁ = ∞ then M p₀.toReal p₁.toReal q₀.toReal C₀ C₁ p q else F p q
  let B (t : ℝ) : ℝ≥0 := Real.toNNReal (A (P t).toReal (Q t).toReal)
  have hP (t : ℝ) : (P t)⁻¹ =
      ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ := by simp [P]
  have hQ (t : ℝ) : (Q t)⁻¹ =
      ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹ := by simp [Q]
  have hp₀zero : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁zero : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hq₀zero : q₀ ≠ 0 := (zero_lt_one.trans_le (hp₀.trans hpq₀)).ne'
  have hq₁zero : q₁ ≠ 0 := (zero_lt_one.trans_le (hp₁.trans hpq₁)).ne'
  have hqfinite : q₀ ≠ ∞ ∨ q₁ ≠ ∞ := by
    by_cases h : q₀ = ∞
    · exact Or.inr (fun h' => hq₀₁ (h.trans h'.symm))
    · exact Or.inl h
  have hpfinite : p₀ ≠ ∞ ∨ p₁ ≠ ∞ := by
    rcases hqfinite with h | h
    · exact Or.inl (lt_of_le_of_lt hpq₀ (lt_top_iff_ne_top.mpr h)).ne
    · exact Or.inr (lt_of_le_of_lt hpq₁ (lt_top_iff_ne_top.mpr h)).ne
  have hreal_one {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ∞) : 1 ≤ r.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hrt).mpr hr
  have hPr (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 ≤ (P t).toReal :=
    hreal_one (marcinkiewiczFull_interpolation_one_le hp₀ hp₁ ⟨ht.1.le, ht.2.le⟩ (hP t))
      (marcinkiewiczFull_interpolation_ne_top hpfinite ht (hP t))
  have hQr (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 ≤ (Q t).toReal :=
    hreal_one (marcinkiewiczFull_interpolation_one_le (hp₀.trans hpq₀) (hp₁.trans hpq₁)
      ⟨ht.1.le, ht.2.le⟩ (hQ t))
      (marcinkiewiczFull_interpolation_ne_top hqfinite ht (hQ t))
  have hcoerce {t R : ℝ} (h : A (P t).toReal (Q t).toReal ≤ R) (hR : 0 ≤ R) :
      (B t : ℝ) ≤ R := by
    simpa only [B, Real.coe_toNNReal'] using max_le h hR
  have hC₀r : 0 < (C₀ : ℝ) := hC₀
  have hC₁r : 0 < (C₁ : ℝ) := hC₁
  let K := 2 * max (C₀ : ℝ) (C₁ : ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hI_bound {a b p q t : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
      {C D : ℝ≥0} (hC : 0 < C) (hD : 0 < D) (ht : t ∈ Ioo (0 : ℝ) 1)
      (hp : p = a / (1 - t)) (hq : q = b / (1 - t)) :
      I a b C D p q ≤ (2 * max (C : ℝ) (D : ℝ)) / t := by
    dsimp only [I]
    have hCr : 0 < (C : ℝ) := hC
    have hDr : 0 < (D : ℝ) := hD
    exact (marcinkiewiczFull_caseI_constant_normalize (C₀ := (C : ℝ)) (C₁ := (D : ℝ))
      ha (zero_lt_one.trans_le hb) hCr hDr ht hp hq).le.trans
        (marcinkiewiczFull_caseI_normalized_le ha hb hCr hDr ht)
  refine ⟨B, ?_, ?_⟩
  · intro t ht p q hp hq 𝕜 _ X Y _ _ μ ν T hm ha hs hw₀ hw₁ f hf
    have hPeq : P t = p := by dsimp only [P]; rw [← hp, inv_inv]
    have hQeq : Q t = q := by dsimp only [Q]; rw [← hq, inv_inv]
    have hBeq : (B t : ℝ≥0∞) = ENNReal.ofReal (A p.toReal q.toReal) := by
      change ENNReal.ofReal (A (P t).toReal (Q t).toReal) = _
      rw [hPeq, hQeq]
    rw [hBeq]
    by_cases hp₀top : p₀ = ∞
    · have hq₀top : q₀ = ∞ := top_unique (hp₀top ▸ hpq₀)
      have hq₁top : q₁ ≠ ∞ := fun h => hq₀₁ (hq₀top.trans h.symm)
      have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
      have harg : 1 - (1 - t) = t := by ring
      have hp' : p⁻¹ = ENNReal.ofReal (1 - (1 - t)) * p₁⁻¹ := by
        simpa only [hp₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hp
      have hq' : q⁻¹ = ENNReal.ofReal (1 - (1 - t)) * q₁⁻¹ := by
        simpa only [hq₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hq
      have hresult := marcinkiewicz_interpolation_bound_top hp₁ hpq₁ hq₁top hC₁ hC₀ ht' hp' hq'
        (fun {g₀ g₁} hg₀ hg₁ => by
          simpa only [add_comm] using hm (by simpa only [hp₀top] using hg₁) hg₀)
        (fun {f₀ f₁ g₀ g₁} hf₀ hf₁ hg₀ hg₁ => by
          simpa only [add_comm] using ha (by simpa only [hp₀top] using hf₁) hf₀
            (by simpa only [hp₀top] using hg₁) hg₀)
        (fun {g} hg => (hw₁ hg).1 hq₁top)
        (fun {g} hg => by
          simpa only [hp₀top] using
            (hw₀ (by simpa only [hp₀top] using hg)).2 hq₀top) hf
      simpa only [A, ite_eq_left hp₀top, I] using hresult
    · by_cases hp₁top : p₁ = ∞
      · have hq₁top : q₁ = ∞ := top_unique (hp₁top ▸ hpq₁)
        have hq₀top : q₀ ≠ ∞ := fun h => hq₀₁ (h.trans hq₁top.symm)
        have hp' : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ := by
          simpa only [hp₁top, ENNReal.inv_top, mul_zero, add_zero] using hp
        have hq' : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ := by
          simpa only [hq₁top, ENNReal.inv_top, mul_zero, add_zero] using hq
        have hresult := marcinkiewicz_interpolation_bound_top hp₀ hpq₀ hq₀top hC₀ hC₁ ht hp' hq'
          (by simpa only [hp₁top] using hm) (by simpa only [hp₁top] using ha)
          (fun {g} hg => (hw₀ hg).1 hq₀top)
          (fun {g} hg => by
            simpa only [hp₁top] using
              (hw₁ (by simpa only [hp₁top] using hg)).2 hq₁top) hf
        simpa only [A, ite_eq_right hp₀top, ite_eq_left hp₁top, I] using hresult
      · by_cases hq₀top : q₀ = ∞
        · have hq₁top : q₁ ≠ ∞ := fun h => hq₀₁ (hq₀top.trans h.symm)
          have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
          have harg : 1 - (1 - t) = t := by ring
          have hp' : p⁻¹ = ENNReal.ofReal (1 - (1 - t)) * p₁⁻¹ +
              ENNReal.ofReal (1 - t) * p₀⁻¹ := by rw [harg, hp, add_comm]
          have hq' : q⁻¹ = ENNReal.ofReal (1 - (1 - t)) * q₁⁻¹ := by
            simpa only [hq₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hq
          have hresult := marcinkiewiczFull_top_output_bound hp₁ hp₀ hpq₁ hp₀top hq₁top
            hC₀ ht' hp' hq'
            (fun {g₀ g₁} hg₀ hg₁ => by simpa only [add_comm] using hm hg₁ hg₀)
            (fun {f₀ f₁ g₀ g₁} hf₀ hf₁ hg₀ hg₁ => by
              simpa only [add_comm] using ha hf₁ hf₀ hg₁ hg₀)
            (fun {g₀ g₁} hg₀ hg₁ c hc => by simpa only [add_comm] using hs hg₁ hg₀ c hc)
            (fun {g} hg => (hw₁ hg).1 hq₁top) (fun {g} hg => (hw₀ hg).2 hq₀top) hf
          simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_left hq₀top, M]
            using hresult
        · by_cases hq₁top : q₁ = ∞
          · have hq' : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ := by
              simpa only [hq₁top, ENNReal.inv_top, mul_zero, add_zero] using hq
            have hresult := marcinkiewiczFull_top_output_bound hp₀ hp₁ hpq₀ hp₁top hq₀top
              hC₁ ht hp hq' hm ha hs (fun {g} hg => (hw₀ hg).1 hq₀top)
              (fun {g} hg => (hw₁ hg).2 hq₁top) hf
            simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_right hq₀top,
              ite_eq_left hq₁top, M]
              using hresult
          · have hresult := marcinkiewicz_interpolation_bound hp₀ hp₁ hpq₀ hpq₁
              hq₀top hq₁top hq₀₁ hC₀ hC₁ ht hp hq hm ha hs
              (fun {g} hg => (hw₀ hg).1 hq₀top) (fun {g} hg => (hw₁ hg).1 hq₁top) hf
            simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_right hq₀top,
              ite_eq_right hq₁top, F]
              using hresult
  · by_cases hp₀top : p₀ = ∞
    · have hq₀top : q₀ = ∞ := top_unique (hp₀top ▸ hpq₀)
      have hq₁top : q₁ ≠ ∞ := fun h => hq₀₁ (hq₀top.trans h.symm)
      have hp₁top : p₁ ≠ ∞ := (lt_of_le_of_lt hpq₁ (lt_top_iff_ne_top.mpr hq₁top)).ne
      have hp₁r := hreal_one hp₁ hp₁top
      have hq₁r := hreal_one (hp₁.trans hpq₁) hq₁top
      have hmajor (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (B t : ℝ) ≤ K / (1 - t) := by
        have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
        have harg : 1 - (1 - t) = t := by ring
        have hp' : (P t)⁻¹ = ENNReal.ofReal (1 - (1 - t)) * p₁⁻¹ := by
          simpa only [hp₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hP t
        have hq' : (Q t)⁻¹ = ENNReal.ofReal (1 - (1 - t)) * q₁⁻¹ := by
          simpa only [hq₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hQ t
        apply hcoerce _ (div_nonneg hK (sub_pos.mpr ht.2).le)
        simpa only [A, ite_eq_left hp₀top, K, max_comm] using
          hI_bound (zero_lt_one.trans_le hp₁r) hq₁r hC₁ hC₀ ht'
            (marcinkiewiczFull_top_toReal ht'.2.le hp')
            (marcinkiewiczFull_top_toReal ht'.2.le hq')
      have hends := marcinkiewiczFull_top_endpoints_eventually_mirror
        (zero_lt_one.trans_le hp₁r) hK hmajor
      refine ⟨fun h => (h hp₀top).elim, fun _ => hends.1, ?_, fun h => (hp₁top h).elim⟩
      intro _
      simpa only [hp₀top, ENNReal.inv_top, mul_zero, zero_add] using hends.2
    · by_cases hp₁top : p₁ = ∞
      · have hq₁top : q₁ = ∞ := top_unique (hp₁top ▸ hpq₁)
        have hq₀top : q₀ ≠ ∞ := fun h => hq₀₁ (h.trans hq₁top.symm)
        have hp₀r := hreal_one hp₀ hp₀top
        have hq₀r := hreal_one (hp₀.trans hpq₀) hq₀top
        have hmajor (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (B t : ℝ) ≤ K / t := by
          have hp' : (P t)⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ := by
            simpa only [hp₁top, ENNReal.inv_top, mul_zero, add_zero] using hP t
          have hq' : (Q t)⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ := by
            simpa only [hq₁top, ENNReal.inv_top, mul_zero, add_zero] using hQ t
          apply hcoerce _ (div_nonneg hK ht.1.le)
          simpa only [A, ite_eq_right hp₀top, ite_eq_left hp₁top, K] using
            hI_bound (zero_lt_one.trans_le hp₀r) hq₀r hC₀ hC₁ ht
              (marcinkiewiczFull_top_toReal ht.2.le hp')
              (marcinkiewiczFull_top_toReal ht.2.le hq')
        refine ⟨?_, fun h => (hp₀top h).elim, fun h => (h hp₁top).elim,
          fun _ => marcinkiewiczFull_top_endpoint_eventually_bounded hK hmajor⟩
        intro _
        simpa only [hp₁top, ENNReal.inv_top, mul_zero, add_zero] using
          marcinkiewiczFull_top_endpoint_eventually (zero_lt_one.trans_le hp₀r) hK hmajor
      · have hp₀r := hreal_one hp₀ hp₀top
        have hp₁r := hreal_one hp₁ hp₁top
        have hp₀pos : 0 < p₀.toReal := zero_lt_one.trans_le hp₀r
        have hp₁pos : 0 < p₁.toReal := zero_lt_one.trans_le hp₁r
        suffices hmajor : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
            (B t : ℝ) ≤ L / (t * (1 - t)) by
          obtain ⟨L, hL, hmajor⟩ := hmajor
          have hends := marcinkiewiczFull_finite_endpoints_eventually hp₀ hp₁ hp₀top hp₁top
            hL hmajor
          exact ⟨fun _ => hends.1, fun h => (hp₀top h).elim,
            fun _ => hends.2, fun h => (hp₁top h).elim⟩
        by_cases hq₀top : q₀ = ∞
        · have hq₁top : q₁ ≠ ∞ := fun h => hq₀₁ (hq₀top.trans h.symm)
          have hq₁r := hreal_one (hp₁.trans hpq₁) hq₁top
          let L := K * p₀.toReal * p₁.toReal
          have hL : 0 ≤ L := by dsimp only [L]; positivity
          refine ⟨L, hL, ?_⟩
          intro t ht
          have hden : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
          have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
          have harg : 1 - (1 - t) = t := by ring
          have hq' : (Q t)⁻¹ = ENNReal.ofReal (1 - (1 - t)) * q₁⁻¹ := by
            simpa only [hq₀top, ENNReal.inv_top, mul_zero, zero_add, harg] using hQ t
          have hbound := marcinkiewiczFull_top_output_constant_le hp₁r hp₀r (hPr t ht) hq₁r
            hC₁r hC₀r ht' (marcinkiewiczFull_top_toReal ht'.2.le hq')
          have hLswap : 2 * max (C₁ : ℝ) (C₀ : ℝ) * p₁.toReal * p₀.toReal = L := by
            dsimp only [L, K]
            rw [max_comm]
            ring
          rw [hLswap] at hbound
          apply hcoerce _ (div_nonneg hL hden.le)
          refine (show A (P t).toReal (Q t).toReal ≤ L / (1 - t) from ?_).trans ?_
          · simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_left hq₀top, M]
              using hbound
          · exact div_le_div_of_nonneg_left hL hden (by nlinarith [sq_nonneg (1 - t)])
        · by_cases hq₁top : q₁ = ∞
          · have hq₀r := hreal_one (hp₀.trans hpq₀) hq₀top
            let L := K * p₀.toReal * p₁.toReal
            have hL : 0 ≤ L := by dsimp only [L]; positivity
            refine ⟨L, hL, ?_⟩
            intro t ht
            have hden : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
            have hq' : (Q t)⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ := by
              simpa only [hq₁top, ENNReal.inv_top, mul_zero, add_zero] using hQ t
            have hbound := marcinkiewiczFull_top_output_constant_le hp₀r hp₁r (hPr t ht) hq₀r
              hC₀r hC₁r ht (marcinkiewiczFull_top_toReal ht.2.le hq')
            apply hcoerce _ (div_nonneg hL hden.le)
            refine (show A (P t).toReal (Q t).toReal ≤ L / t from ?_).trans ?_
            · simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_right hq₀top,
                ite_eq_left hq₁top, M, L, K]
                using hbound
            · exact div_le_div_of_nonneg_left hL hden (by nlinarith [sq_nonneg t])
          · have hq₀r := hreal_one (hp₀.trans hpq₀) hq₀top
            have hq₁r := hreal_one (hp₁.trans hpq₁) hq₁top
            have hq₀pos : 0 < q₀.toReal := zero_lt_one.trans_le hq₀r
            have hq₁pos : 0 < q₁.toReal := zero_lt_one.trans_le hq₁r
            have hneq : q₀.toReal ≠ q₁.toReal := by
              intro heq
              apply hq₀₁
              rw [← ENNReal.ofReal_toReal hq₀top, heq, ENNReal.ofReal_toReal hq₁top]
            let L := 2 * (1 + (q₁.toReal * ((C₀ : ℝ) ^ q₀.toReal *
              p₀.toReal ^ (q₀.toReal / p₀.toReal)) +
              q₀.toReal * ((C₁ : ℝ) ^ q₁.toReal * p₁.toReal ^ (q₁.toReal / p₁.toReal))) /
                |q₁.toReal - q₀.toReal|)
            have hL : 0 ≤ L := by dsimp only [L]; positivity
            refine ⟨L, hL, ?_⟩
            intro t ht
            have hden : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
            apply hcoerce _ (div_nonneg hL hden.le)
            have hbound := marcinkiewiczFull_finite_constant_le hp₀pos hp₁pos hq₀pos hq₁pos
              (hPr t ht) (hQr t ht) C₀.coe_nonneg C₁.coe_nonneg hneq ht
              (marcinkiewiczFull_interpolation_toReal hq₀zero hq₁zero ⟨ht.1.le, ht.2.le⟩ (hQ t))
            simpa only [A, ite_eq_right hp₀top, ite_eq_right hp₁top, ite_eq_right hq₀top,
              ite_eq_right hq₁top, F, L]
              using hbound

end AnalysisBase.Lp
