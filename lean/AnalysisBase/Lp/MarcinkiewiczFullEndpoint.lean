/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MarcinkiewiczFullFinite

/-!
# Endpoint bounds for the full Marcinkiewicz interpolation theorem

This module proves the explicit Case I bound in Folland's Theorem 6.28 and the output-space
intersection estimates used when the input exponents agree. It also supplies harmonic-exponent
identities, normalizations of the constants, and their endpoint bounds. No lemmas from
`Marcinkiewicz.lean` or `MarcinkiewiczTop.lean` are adapted directly in this file; the measure
theory is supplied by the truncation and finite-moment helper modules.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- Harmonic interpolation preserves the lower bound one on the exponents. -/
theorem marcinkiewiczFull_interpolation_one_le {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹) :
    1 ≤ p := by
  apply ENNReal.inv_le_one.mp
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]
    norm_num
  calc
    p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ := hp
    _ ≤ ENNReal.ofReal (1 - t) * 1 + ENNReal.ofReal t * 1 :=
      add_le_add (mul_le_mul_right (ENNReal.inv_le_one.mpr hp₀) _)
        (mul_le_mul_right (ENNReal.inv_le_one.mpr hp₁) _)
    _ = 1 := by simpa only [mul_one] using hsum

/-- An interior harmonic interpolation is finite if at least one endpoint is finite. -/
theorem marcinkiewiczFull_interpolation_ne_top {p₀ p₁ p : ℝ≥0∞}
    (hfinite : p₀ ≠ ∞ ∨ p₁ ≠ ∞) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹) :
    p ≠ ∞ := by
  apply ENNReal.inv_ne_zero.mp
  apply ne_of_gt
  rw [hp]
  rcases hfinite with hp₀ | hp₁
  · have hpos : 0 < ENNReal.ofReal (1 - t) * p₀⁻¹ :=
      ENNReal.mul_pos_iff.mpr
        ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2), ENNReal.inv_pos.mpr hp₀⟩
    exact hpos.trans_le (le_add_right le_rfl)
  · have hpos : 0 < ENNReal.ofReal t * p₁⁻¹ :=
      ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr ht.1, ENNReal.inv_pos.mpr hp₁⟩
    exact hpos.trans_le (le_add_left le_rfl)

/-- An interior exponent between endpoints at least one has positive finite real value. -/
theorem marcinkiewiczFull_interpolation_toReal_pos {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hfinite : p₀ ≠ ∞ ∨ p₁ ≠ ∞)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹) :
    0 < p.toReal := by
  have hone := marcinkiewiczFull_interpolation_one_le hp₀ hp₁ ⟨ht.1.le, ht.2.le⟩ hp
  exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hone))
    (marcinkiewiczFull_interpolation_ne_top hfinite ht hp)

/-- Harmonic interpolation preserves the comparison of input and output exponents. -/
theorem marcinkiewiczFull_interpolation_le {p₀ p₁ q₀ q₁ p q : ℝ≥0∞}
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) {t : ℝ}
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹) :
    p ≤ q := by
  apply ENNReal.inv_le_inv.mp
  rw [hp, hq]
  exact add_le_add (mul_le_mul_right (ENNReal.inv_le_inv.mpr hpq₀) _)
    (mul_le_mul_right (ENNReal.inv_le_inv.mpr hpq₁) _)

/-- The extended-real interpolation equation gives the usual real reciprocal equation. -/
theorem marcinkiewiczFull_interpolation_toReal {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹) :
    p.toReal⁻¹ = (1 - t) * p₀.toReal⁻¹ + t * p₁.toReal⁻¹ := by
  have h₀ : ENNReal.ofReal (1 - t) * p₀⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₀)
  have h₁ : ENNReal.ofReal t * p₁⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₁)
  have h := congrArg ENNReal.toReal hp
  simpa only [ENNReal.toReal_add h₀ h₁, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1] using h

/-- Interior harmonic interpolation of positive real exponents is strictly between them. -/
theorem marcinkiewiczFull_interpolation_real_mem_Ioo {p₀ p₁ p : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p) (hp₀₁ : p₀ < p₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) : p ∈ Ioo p₀ p₁ := by
  have hi : p₁⁻¹ < p₀⁻¹ := (inv_lt_inv₀ hp₁ hp₀).mpr hp₀₁
  constructor
  · apply (inv_lt_inv₀ hp hp₀).mp
    nlinarith [mul_pos ht.1 (sub_pos.mpr hi)]
  · apply (inv_lt_inv₀ hp₁ hp).mp
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hi)]

/-- Distinct real endpoint exponents cannot equal an interior interpolated exponent. -/
theorem marcinkiewiczFull_interpolation_real_ne_endpoints {p₀ p₁ p : ℝ}
    (hp₀₁ : p₀ ≠ p₁) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) : p ≠ p₀ ∧ p ≠ p₁ := by
  constructor
  · intro heq
    have hm : t * (p₁⁻¹ - p₀⁻¹) = 0 := by rw [heq] at h; nlinarith [h]
    have hd := (mul_eq_zero.mp hm).resolve_left ht.1.ne'
    exact hp₀₁ (inv_injective (sub_eq_zero.mp hd).symm)
  · intro heq
    have hm : (1 - t) * (p₀⁻¹ - p₁⁻¹) = 0 := by rw [heq] at h; nlinarith [h]
    have hd := (mul_eq_zero.mp hm).resolve_left (sub_pos.mpr ht.2).ne'
    exact hp₀₁ (inv_injective (sub_eq_zero.mp hd))

/-- The reciprocal differences are proportional along the interpolation segment. -/
theorem marcinkiewiczFull_sigma_cross_identity {p₀ p₁ q₀ q₁ p q t : ℝ}
    (hp : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hq : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    (q⁻¹ - q₀⁻¹) * (p⁻¹ - p₁⁻¹) = (q⁻¹ - q₁⁻¹) * (p⁻¹ - p₀⁻¹) := by
  rw [hp, hq]
  ring

/-- The two formulas for Folland's truncation exponent `σ` in (6.32) agree. -/
theorem marcinkiewiczFull_sigma_eq {p₀ p₁ q₀ q₁ p q t : ℝ}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpp₀ : p - p₀ ≠ 0) (hpp₁ : p - p₁ ≠ 0)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    p₀ * (q - q₀) / (q₀ * (p - p₀)) = p₁ * (q - q₁) / (q₁ * (p - p₁)) := by
  have h := marcinkiewiczFull_sigma_cross_identity hpi hqi
  field_simp [hp₀, hp₁, hq₀, hq₁, hp, hq] at h
  field_simp [hq₀, hq₁, hpp₀, hpp₁]
  nlinarith [h]

/-- Either formula for `σ` makes the remaining layer-cake exponent equal to `p - 1`. -/
theorem marcinkiewiczFull_sigma_moment_exponent {pⱼ qⱼ p q σ : ℝ}
    (hpⱼ : pⱼ ≠ 0) (hqⱼ : qⱼ ≠ 0) (_hppⱼ : p - pⱼ ≠ 0) (hqqⱼ : q - qⱼ ≠ 0)
    (hσ : σ = pⱼ * (q - qⱼ) / (qⱼ * (p - pⱼ))) :
    pⱼ - 1 + (1 / σ) * (q - qⱼ) / (qⱼ / pⱼ) = p - 1 := by
  rw [hσ]
  field_simp [hpⱼ, hqⱼ, hqqⱼ]
  ring

/-- Algebraic properties of the truncation exponent in Folland's finite-output case. -/
theorem marcinkiewiczFull_sigma_properties {p₀ p₁ q₀ q₁ p q t : ℝ}
    (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hpp₀ : p₀ < p) (hpp₁ : p < p₁) (hqq : q₀ ≠ q₁)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    let σ := p₀ * (q - q₀) / (q₀ * (p - p₀))
    σ ≠ 0 ∧ q - q₀ ≠ 0 ∧ q - q₁ ≠ 0 ∧
      (0 < q - q₀ ↔ 0 < σ) ∧ (0 < q - q₁ ↔ σ < 0) ∧
      (p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1) ∧
      (p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1) := by
  dsimp only
  have hppos : 0 < p := hp₀.trans hpp₀
  have hp₁ : 0 < p₁ := hppos.trans hpp₁
  have hqinv : 0 < q⁻¹ := by
    rw [hqi]
    exact add_pos (mul_pos (sub_pos.mpr ht.2) (inv_pos.mpr hq₀))
      (mul_pos ht.1 (inv_pos.mpr hq₁))
  have hqpos : 0 < q := inv_pos.mp hqinv
  have hqne := marcinkiewiczFull_interpolation_real_ne_endpoints hqq ht hqi
  have hqgap₀ : q - q₀ ≠ 0 := sub_ne_zero.mpr hqne.1
  have hqgap₁ : q - q₁ ≠ 0 := sub_ne_zero.mpr hqne.2
  have hpgap₀ : p - p₀ ≠ 0 := (sub_pos.mpr hpp₀).ne'
  have hpgap₁ : p - p₁ ≠ 0 := (sub_neg.mpr hpp₁).ne
  have hden₀ : 0 < q₀ * (p - p₀) := mul_pos hq₀ (sub_pos.mpr hpp₀)
  have hden₁ : q₁ * (p - p₁) < 0 := mul_neg_of_pos_of_neg hq₁ (sub_neg.mpr hpp₁)
  have hσeq := marcinkiewiczFull_sigma_eq hp₀.ne' hp₁.ne' hq₀.ne' hq₁.ne'
    hppos.ne' hqpos.ne' hpgap₀ hpgap₁ hpi hqi
  refine ⟨div_ne_zero (mul_ne_zero hp₀.ne' hqgap₀) hden₀.ne', hqgap₀, hqgap₁, ?_, ?_,
    marcinkiewiczFull_sigma_moment_exponent hp₀.ne' hq₀.ne' hpgap₀ hqgap₀ rfl,
    marcinkiewiczFull_sigma_moment_exponent hp₁.ne' hq₁.ne' hpgap₁ hqgap₁ hσeq⟩
  · rw [div_pos_iff_of_pos_right hden₀, mul_pos_iff_of_pos_left hp₀]
  · rw [hσeq, div_neg_iff]
    simp only [mul_pos_iff_of_pos_left hp₁, hden₁, not_lt.mpr hden₁.le, and_true,
      and_false, or_false]

/-- The exceptional-case cutoff makes the remaining finite-output moment have exponent `p`. -/
theorem marcinkiewiczFull_top_output_sigma_exponent {p₀ p₁ p q₀ q t : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p) (hq₀ : 0 < q₀) (hq : 0 < q)
    (hpi : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹)
    (hqi : q⁻¹ = (1 - t) * q₀⁻¹) :
    p₀ - 1 + (1 / (p₁ / (p₁ - p))) * (q - q₀) / (q₀ / p₀) = p - 1 := by
  have hpp : p₀ * p₁ = (1 - t) * p * p₁ + t * p * p₀ := by
    field_simp [hp₀.ne', hp₁.ne', hp.ne'] at hpi
    nlinarith [hpi]
  have hqq : q₀ = (1 - t) * q := by
    field_simp [hq₀.ne', hq.ne'] at hqi
    nlinarith [hqi]
  have hprod := congrArg (fun x : ℝ => x * q) hpp
  field_simp [hp₀.ne', hp₁.ne', hq₀.ne']
  rw [hqq]
  nlinarith [hprod]

/-- The distance to the first finite input endpoint has an explicit factor `t`. -/
theorem marcinkiewiczFull_interpolation_real_sub_left {p₀ p₁ p t : ℝ}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0)
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) :
    p - p₀ = t * p * (p₁ - p₀) / p₁ := by
  field_simp [hp₀, hp₁, hp] at h
  apply (eq_div_iff hp₁).mpr
  nlinarith [h]

/-- The distance to the second finite input endpoint has an explicit factor `1 - t`. -/
theorem marcinkiewiczFull_interpolation_real_sub_right {p₀ p₁ p t : ℝ}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0)
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) :
    p - p₁ = (1 - t) * p * (p₀ - p₁) / p₀ := by
  field_simp [hp₀, hp₁, hp] at h
  apply (eq_div_iff hp₀).mpr
  nlinarith [h]

/-- The first output gap cancels the interpolated exponent in Folland's finite constant. -/
theorem marcinkiewiczFull_interpolation_gap_ratio_left {q₀ q₁ q t : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 0 < q) (hne : q₀ ≠ q₁)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    q / |q - q₀| = q₁ / (t * |q₁ - q₀|) := by
  have hgap : 0 < |q₁ - q₀| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have habs : |q - q₀| = t * q * |q₁ - q₀| / q₁ := by
    rw [marcinkiewiczFull_interpolation_real_sub_left hq₀.ne' hq₁.ne' hq.ne' h,
      abs_div, abs_mul, abs_mul, abs_of_pos ht.1, abs_of_pos hq, abs_of_pos hq₁]
  rw [habs]
  field_simp [ht.1.ne', hq.ne', hq₁.ne', hgap.ne']

/-- The second output gap has the corresponding factor `1 - t`. -/
theorem marcinkiewiczFull_interpolation_gap_ratio_right {q₀ q₁ q t : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 0 < q) (hne : q₀ ≠ q₁)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    q / |q - q₁| = q₀ / ((1 - t) * |q₁ - q₀|) := by
  have htc : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have h' : q⁻¹ = (1 - (1 - t)) * q₁⁻¹ + (1 - t) * q₀⁻¹ := by rw [h]; ring
  simpa only [abs_sub_comm] using
    marcinkiewiczFull_interpolation_gap_ratio_left hq₁ hq₀ hq hne.symm htc h'

/-- A positive harmonic interpolant is bounded by the larger endpoint. -/
theorem marcinkiewiczFull_interpolation_real_le_max {p₀ p₁ p t : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) : p ≤ max p₀ p₁ := by
  have hmax : 0 < max p₀ p₁ := hp₀.trans_le (le_max_left _ _)
  apply (inv_le_inv₀ hmax hp).mp
  calc
    (max p₀ p₁)⁻¹ = (1 - t) * (max p₀ p₁)⁻¹ + t * (max p₀ p₁)⁻¹ := by ring
    _ ≤ (1 - t) * p₀⁻¹ + t * p₁⁻¹ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hmax hp₀).mpr (le_max_left _ _))
          (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hmax hp₁).mpr (le_max_right _ _)) ht.1)
    _ = p⁻¹ := h.symm

/-- A reciprocal-distance majorant gives a uniform product bound at the first endpoint. -/
theorem marcinkiewiczFull_finite_endpoint_product_le {p₀ p₁ p t B K : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hhalf : t ≤ 1 / 2) (hK : 0 ≤ K) (hB : B ≤ K / (t * (1 - t)))
    (h : p⁻¹ = (1 - t) * p₀⁻¹ + t * p₁⁻¹) :
    B * |p - p₀| ≤ 2 * K * max p₀ p₁ * |p₁ - p₀| / p₁ := by
  have hmax : 0 < max p₀ p₁ := hp₀.trans_le (le_max_left _ _)
  have hpmax := marcinkiewiczFull_interpolation_real_le_max hp₀ hp₁ hp
    ⟨ht.1.le, ht.2.le⟩ h
  have habs : |p - p₀| = t * p * |p₁ - p₀| / p₁ := by
    rw [marcinkiewiczFull_interpolation_real_sub_left hp₀.ne' hp₁.ne' hp.ne' h,
      abs_div, abs_mul, abs_mul, abs_of_pos ht.1, abs_of_pos hp, abs_of_pos hp₁]
  have hquot : p / (1 - t) ≤ 2 * max p₀ p₁ := by
    apply (div_le_iff₀ (sub_pos.mpr ht.2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hhalf hmax.le]
  calc
    B * |p - p₀| ≤ K / (t * (1 - t)) * |p - p₀| :=
      mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    _ = (K * |p₁ - p₀| / p₁) * (p / (1 - t)) := by
      rw [habs]
      field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne', hp₁.ne']
    _ ≤ (K * |p₁ - p₀| / p₁) * (2 * max p₀ p₁) :=
      mul_le_mul_of_nonneg_left hquot (div_nonneg (mul_nonneg hK (abs_nonneg _)) hp₁.le)
    _ = 2 * K * max p₀ p₁ * |p₁ - p₀| / p₁ := by ring

/-- In Case I the real exponent is the finite endpoint divided by `1 - t`. -/
theorem marcinkiewiczFull_top_toReal {p₀ p : ℝ≥0∞} {t : ℝ} (ht : t ≤ 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹) :
    p.toReal = p₀.toReal / (1 - t) := by
  have h := congrArg ENNReal.toReal hp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht)] at h
  apply inv_injective
  simpa [div_eq_mul_inv, mul_comm] using h

/-- The interpolated exponent in Case I is strictly larger than its positive endpoint. -/
theorem marcinkiewiczFull_top_toReal_lt {p₀ p : ℝ≥0∞} (hp₀ : 0 < p₀.toReal)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹) :
    p₀.toReal < p.toReal := by
  rw [marcinkiewiczFull_top_toReal ht.2.le hp]
  apply (lt_div_iff₀ (sub_pos.mpr ht.2)).mpr
  nlinarith [mul_pos hp₀ ht.1]

/-- Case I has `p / p₀ = 1 / (1 - t)`, the identity giving degree one in `f`. -/
theorem marcinkiewiczFull_top_ratio {p₀ p : ℝ≥0∞} (hp₀ : p₀.toReal ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹) :
    p.toReal / p₀.toReal = 1 / (1 - t) := by
  rw [marcinkiewiczFull_top_toReal ht.2.le hp]
  field_simp [hp₀]

/-- The two exponent ratios agree when the second input and output endpoints are infinity. -/
theorem marcinkiewiczFull_top_ratio_eq {p₀ q₀ p q : ℝ≥0∞}
    (hp₀ : p₀.toReal ≠ 0) (hq₀ : q₀.toReal ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹) :
    p.toReal / p₀.toReal = q.toReal / q₀.toReal := by
  rw [marcinkiewiczFull_top_ratio hp₀ ht hp, marcinkiewiczFull_top_ratio hq₀ ht hq]

/-- Case I's power of the input norm is exactly the output exponent. -/
theorem marcinkiewiczFull_top_degree {p₀ q₀ p q : ℝ≥0∞}
    (hp₀ : p₀.toReal ≠ 0) (hq₀ : q₀.toReal ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹) :
    p.toReal * (q₀.toReal / p₀.toReal) = q.toReal := by
  have h := marcinkiewiczFull_top_ratio_eq hp₀ hq₀ ht hp hq
  calc
    p.toReal * (q₀.toReal / p₀.toReal) = (p.toReal / p₀.toReal) * q₀.toReal := by ring
    _ = (q.toReal / q₀.toReal) * q₀.toReal := by rw [h]
    _ = q.toReal := div_mul_cancel₀ _ hq₀

/-- A weighted geometric mean of positive weak-type constants is bounded by their maximum. -/
theorem marcinkiewiczFull_constants_le_max {C₀ C₁ t : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (ht : t ∈ Icc (0 : ℝ) 1) :
    C₀ ^ (1 - t) * C₁ ^ t ≤ max C₀ C₁ := by
  have hmax : 0 < max C₀ C₁ := hC₀.trans_le (le_max_left _ _)
  calc
    C₀ ^ (1 - t) * C₁ ^ t ≤ (max C₀ C₁) ^ (1 - t) * (max C₀ C₁) ^ t := by
      exact mul_le_mul
        (Real.rpow_le_rpow hC₀.le (le_max_left _ _) (sub_nonneg.mpr ht.2))
        (Real.rpow_le_rpow hC₁.le (le_max_right _ _) ht.1)
        (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hmax.le _)
    _ = (max C₀ C₁) ^ ((1 - t) + t) := (Real.rpow_add hmax _ _).symm
    _ = max C₀ C₁ := by simp

/-- A power with exponent in `[0, 1]` is bounded by one plus its nonnegative base. -/
theorem marcinkiewiczFull_rpow_le_one_add {x r : ℝ} (hx : 0 ≤ x)
    (hr : r ∈ Icc (0 : ℝ) 1) : x ^ r ≤ 1 + x := by
  by_cases hsmall : x ≤ 1
  · exact (Real.rpow_le_one hx hsmall hr.1).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hsmall) hr.2).trans (by linarith)

/-- Fixed coefficients in the finite-output constant admit a reciprocal-distance majorant. -/
theorem marcinkiewiczFull_finite_constant_le_of_coefficients {q₀ q₁ q t A₀ A₁ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 1 ≤ q) (hne : q₀ ≠ q₁)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    2 * (q * (A₀ / |q - q₀| + A₁ / |q - q₁|)) ^ (1 / q) ≤
      (2 * (1 + (q₁ * A₀ + q₀ * A₁) / |q₁ - q₀|)) / (t * (1 - t)) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have htpos : 0 < t := ht.1
  have hsubpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hgap : 0 < |q₁ - q₀| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hden : 0 < t * (1 - t) := mul_pos htpos hsubpos
  have hden_le : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg t]
  have hbase : 0 ≤ q * (A₀ / |q - q₀| + A₁ / |q - q₁|) := by positivity
  have hbase_eq : q * (A₀ / |q - q₀| + A₁ / |q - q₁|) =
      (q₁ * A₀ * (1 - t) + q₀ * A₁ * t) / (|q₁ - q₀| * (t * (1 - t))) := by
    calc
      q * (A₀ / |q - q₀| + A₁ / |q - q₁|) =
          (q / |q - q₀|) * A₀ + (q / |q - q₁|) * A₁ := by ring
      _ = (q₁ / (t * |q₁ - q₀|)) * A₀ +
          (q₀ / ((1 - t) * |q₁ - q₀|)) * A₁ := by
        rw [marcinkiewiczFull_interpolation_gap_ratio_left hq₀ hq₁ hqpos hne ht h,
          marcinkiewiczFull_interpolation_gap_ratio_right hq₀ hq₁ hqpos hne ht h]
      _ = _ := by field_simp [htpos.ne', hsubpos.ne', hgap.ne']
  have hnumerator : q₁ * A₀ * (1 - t) + q₀ * A₁ * t ≤ q₁ * A₀ + q₀ * A₁ := by
    nlinarith [mul_nonneg (mul_nonneg hq₁.le hA₀) htpos.le,
      mul_nonneg (mul_nonneg hq₀.le hA₁) hsubpos.le]
  have hbound : q * (A₀ / |q - q₀| + A₁ / |q - q₁|) ≤
      ((q₁ * A₀ + q₀ * A₁) / |q₁ - q₀|) / (t * (1 - t)) := by
    rw [hbase_eq, div_div]
    exact div_le_div_of_nonneg_right hnumerator (mul_pos hgap hden).le
  have hrpow := marcinkiewiczFull_rpow_le_one_add hbase
    ⟨(one_div_pos.mpr hqpos).le, (div_le_one hqpos).mpr hq⟩
  calc
    2 * (q * (A₀ / |q - q₀| + A₁ / |q - q₁|)) ^ (1 / q)
        ≤ 2 * (1 + q * (A₀ / |q - q₀| + A₁ / |q - q₁|)) := by linarith
    _ ≤ 2 * (1 + ((q₁ * A₀ + q₀ * A₁) / |q₁ - q₀|) / (t * (1 - t))) := by
      linarith
    _ ≤ (2 * (1 + (q₁ * A₀ + q₀ * A₁) / |q₁ - q₀|)) / (t * (1 - t)) := by
      apply (le_div_iff₀ hden).mpr
      have hcancel : (((q₁ * A₀ + q₀ * A₁) / |q₁ - q₀|) / (t * (1 - t))) *
          (t * (1 - t)) = (q₁ * A₀ + q₀ * A₁) / |q₁ - q₀| :=
        div_mul_cancel₀ _ hden.ne'
      nlinarith [hcancel]

/-- A data-only majorant of Folland's finite-output constant controls both endpoints. -/
theorem marcinkiewiczFull_finite_constant_le {p₀ p₁ q₀ q₁ p q C₀ C₁ t : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hne : q₀ ≠ q₁)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : q⁻¹ = (1 - t) * q₀⁻¹ + t * q₁⁻¹) :
    2 * (q * (C₀ ^ q₀ * (p₀ / p) ^ (q₀ / p₀) / |q - q₀| +
        C₁ ^ q₁ * (p₁ / p) ^ (q₁ / p₁) / |q - q₁|)) ^ (1 / q) ≤
      (2 * (1 + (q₁ * (C₀ ^ q₀ * p₀ ^ (q₀ / p₀)) +
        q₀ * (C₁ ^ q₁ * p₁ ^ (q₁ / p₁))) / |q₁ - q₀|)) / (t * (1 - t)) := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hratio₀ : p₀ / p ≤ p₀ := by
    apply (div_le_iff₀ hppos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp hp₀.le]
  have hratio₁ : p₁ / p ≤ p₁ := by
    apply (div_le_iff₀ hppos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp hp₁.le]
  have hcoeff₀ : C₀ ^ q₀ * (p₀ / p) ^ (q₀ / p₀) ≤ C₀ ^ q₀ * p₀ ^ (q₀ / p₀) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hp₀.le hppos.le) hratio₀ (div_nonneg hq₀.le hp₀.le))
      (Real.rpow_nonneg hC₀ _)
  have hcoeff₁ : C₁ ^ q₁ * (p₁ / p) ^ (q₁ / p₁) ≤ C₁ ^ q₁ * p₁ ^ (q₁ / p₁) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hp₁.le hppos.le) hratio₁ (div_nonneg hq₁.le hp₁.le))
      (Real.rpow_nonneg hC₁ _)
  refine le_trans ?_ (marcinkiewiczFull_finite_constant_le_of_coefficients
    hq₀ hq₁ hq hne (by positivity) (by positivity) ht h)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow (by positivity) _ (one_div_nonneg.mpr hqpos.le)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hcoeff₀ (abs_nonneg _))
      (div_le_div_of_nonneg_right hcoeff₁ (abs_nonneg _))) hqpos.le

/-- Normalize the exceptional-case constant when only the second output exponent is infinity. -/
theorem marcinkiewiczFull_top_output_constant_normalize {p₀ p₁ p q₀ q C₀ C₁ t : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p) (hq₀ : 0 < q₀)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q = q₀ / (1 - t)) :
    2 * (q * C₀ ^ q₀ * C₁ ^ (q - q₀) * (p₀ / p) ^ (q₀ / p₀) *
        (p₁ / p) ^ ((q - q₀) / p₁) / (q - q₀)) ^ (1 / q) =
      2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (p₀ / p) ^ ((1 - t) / p₀) * (p₁ / p) ^ (t / p₁) := by
  have htpos : 0 < t := ht.1
  have hsubpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hqpos : 0 < q := by rw [hq]; positivity
  have hqgap : 0 < q - q₀ := by
    rw [hq, sub_pos, lt_div_iff₀ hsubpos]
    nlinarith [mul_pos hq₀ htpos]
  have hqt : q / (q - q₀) = 1 / t := by
    apply (div_eq_div_iff hqgap.ne' htpos.ne').mpr
    rw [hq]
    field_simp [hsubpos.ne']
    ring
  have hqinv : 1 / q = (1 - t) / q₀ := by rw [hq]; field_simp
  have hexp₀ : q₀ * (1 / q) = 1 - t := by rw [hqinv]; field_simp
  have hexp₁ : (q - q₀) * (1 / q) = t := by
    rw [hqinv, hq]
    field_simp
    ring
  have hexp_p₀ : (q₀ / p₀) * (1 / q) = (1 - t) / p₀ := by
    rw [hqinv]
    field_simp
  have hexp_p₁ : ((q - q₀) / p₁) * (1 / q) = t / p₁ := by
    calc
      ((q - q₀) / p₁) * (1 / q) = ((q - q₀) * (1 / q)) / p₁ := by ring
      _ = t / p₁ := by rw [hexp₁]
  have htroot : (1 / t) ^ (1 / q) = t ^ (-(1 - t) / q₀) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, hqinv]
    congr 1
    ring
  have hinside : q * C₀ ^ q₀ * C₁ ^ (q - q₀) * (p₀ / p) ^ (q₀ / p₀) *
      (p₁ / p) ^ ((q - q₀) / p₁) / (q - q₀) =
      (q / (q - q₀)) * (C₀ ^ q₀ * C₁ ^ (q - q₀)) *
        (p₀ / p) ^ (q₀ / p₀) * (p₁ / p) ^ ((q - q₀) / p₁) := by ring
  rw [hinside, hqt, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hC₀.le _) (Real.rpow_nonneg hC₁.le _)]
  rw [← Real.rpow_mul hC₀.le, ← Real.rpow_mul hC₁.le,
    ← Real.rpow_mul (div_nonneg hp₀.le hp.le), ← Real.rpow_mul (div_nonneg hp₁.le hp.le),
    hexp₀, hexp₁, hexp_p₀, hexp_p₁, htroot]
  ring

/-- Endpoint ratios raised to exponents in `[0, 1]` admit a data-only bound. -/
theorem marcinkiewiczFull_ratio_rpow_le {a p r : ℝ} (ha : 1 ≤ a) (hp : 1 ≤ p)
    (hr : r ∈ Icc (0 : ℝ) 1) : (a / p) ^ r ≤ a := by
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hratio : a / p ≤ a := by
    apply (div_le_iff₀ hppos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp hapos.le]
  by_cases hsmall : a / p ≤ 1
  · exact (Real.rpow_le_one (div_nonneg hapos.le hppos.le) hsmall hr.1).trans ha
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hsmall) hr.2).trans hratio

/-- The exceptional-case constant has a data-only `K / t` majorant. -/
theorem marcinkiewiczFull_top_output_normalized_le {p₀ p₁ p q₀ C₀ C₁ t : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hq₀ : 1 ≤ q₀)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (p₀ / p) ^ ((1 - t) / p₀) * (p₁ / p) ^ (t / p₁) ≤
      (2 * max C₀ C₁ * p₀ * p₁) / t := by
  have hp₀pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hq₀pos : 0 < q₀ := zero_lt_one.trans_le hq₀
  have htpos : 0 < t := ht.1
  have hsubpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hmax : 0 < max C₀ C₁ := hC₀.trans_le (le_max_left _ _)
  have hexp : -1 ≤ -(1 - t) / q₀ := by
    apply (le_div_iff₀ hq₀pos).mpr
    linarith
  have htbound : t ^ (-(1 - t) / q₀) ≤ t⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_ge htpos ht.2.le hexp
  have hmiddle := marcinkiewiczFull_constants_le_max hC₀ hC₁ ⟨ht.1.le, ht.2.le⟩
  have hratio₀ := marcinkiewiczFull_ratio_rpow_le hp₀ hp
    (show (1 - t) / p₀ ∈ Icc (0 : ℝ) 1 from
      ⟨(div_pos hsubpos hp₀pos).le, (div_le_one hp₀pos).mpr (by linarith)⟩)
  have hratio₁ := marcinkiewiczFull_ratio_rpow_le hp₁ hp
    (show t / p₁ ∈ Icc (0 : ℝ) 1 from
      ⟨(div_pos htpos hp₁pos).le, (div_le_one hp₁pos).mpr (by linarith [ht.2])⟩)
  calc
    2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (p₀ / p) ^ ((1 - t) / p₀) * (p₁ / p) ^ (t / p₁)
        ≤ (2 * t⁻¹ * max C₀ C₁ * p₀) * p₁ := by
          exact mul_le_mul
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left htbound (by norm_num)) hmiddle
                (by positivity) (by positivity)) hratio₀ (by positivity) (by positivity))
            hratio₁ (by positivity) (by positivity)
    _ = (2 * max C₀ C₁ * p₀ * p₁) / t := by ring

/-- A data-only majorant for the full exceptional-case constant. -/
theorem marcinkiewiczFull_top_output_constant_le {p₀ p₁ p q₀ q C₀ C₁ t : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hq₀ : 1 ≤ q₀)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q = q₀ / (1 - t)) :
    2 * (q * C₀ ^ q₀ * C₁ ^ (q - q₀) * (p₀ / p) ^ (q₀ / p₀) *
        (p₁ / p) ^ ((q - q₀) / p₁) / (q - q₀)) ^ (1 / q) ≤
      (2 * max C₀ C₁ * p₀ * p₁) / t := by
  rw [marcinkiewiczFull_top_output_constant_normalize (zero_lt_one.trans_le hp₀)
    (zero_lt_one.trans_le hp₁) (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq₀)
    hC₀ hC₁ ht hq]
  exact marcinkiewiczFull_top_output_normalized_le hp₀ hp₁ hp hq₀ hC₀ hC₁ ht

/-- Folland's printed Case I constant in a form suitable for endpoint estimates. -/
theorem marcinkiewiczFull_caseI_constant_normalize {p₀ q₀ p q C₀ C₁ t : ℝ}
    (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hp : p = p₀ / (1 - t)) (hq : q = q₀ / (1 - t)) :
    2 * (q * C₀ ^ q₀ * C₁ ^ (q - q₀) * (p₀ / p) ^ (q₀ / p₀) /
        (q - q₀)) ^ (1 / q) =
      2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (1 - t) ^ ((1 - t) / p₀) := by
  have htpos : 0 < t := ht.1
  have hsubpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hqgap : 0 < q - q₀ := by
    rw [hq, sub_pos, lt_div_iff₀ hsubpos]
    nlinarith [mul_pos hq₀ htpos]
  have hqt : q / (q - q₀) = 1 / t := by
    apply (div_eq_div_iff hqgap.ne' htpos.ne').mpr
    rw [hq]
    field_simp [hsubpos.ne']
    ring
  have hpt : p₀ / p = 1 - t := by
    rw [hp]
    field_simp
  have hqinv : 1 / q = (1 - t) / q₀ := by
    rw [hq]
    field_simp
  have hexp₀ : q₀ * (1 / q) = 1 - t := by rw [hqinv]; field_simp
  have hexp₁ : (q - q₀) * (1 / q) = t := by
    rw [hqinv, hq]
    field_simp
    ring
  have hexp_p : (q₀ / p₀) * (1 / q) = (1 - t) / p₀ := by
    rw [hqinv]
    field_simp
  have htroot : (1 / t) ^ (1 / q) = t ^ (-(1 - t) / q₀) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, hqinv]
    congr 1
    ring
  have hinside : q * C₀ ^ q₀ * C₁ ^ (q - q₀) * (p₀ / p) ^ (q₀ / p₀) /
      (q - q₀) = (q / (q - q₀)) * (C₀ ^ q₀ * C₁ ^ (q - q₀)) *
        (p₀ / p) ^ (q₀ / p₀) := by ring
  rw [hinside, hqt, hpt, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hC₀.le _) (Real.rpow_nonneg hC₁.le _)]
  rw [← Real.rpow_mul hC₀.le, ← Real.rpow_mul hC₁.le, ← Real.rpow_mul hsubpos.le,
    hexp₀, hexp₁, hexp_p, htroot]
  ring

/-- A simple majorant for the normalized Case I constant near its finite endpoint. -/
theorem marcinkiewiczFull_caseI_normalized_le {p₀ q₀ C₀ C₁ t : ℝ}
    (hp₀ : 0 < p₀) (hq₀ : 1 ≤ q₀) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (1 - t) ^ ((1 - t) / p₀) ≤ 2 * max C₀ C₁ / t := by
  have hqpos : 0 < q₀ := zero_lt_one.trans_le hq₀
  have hexp : -1 ≤ -(1 - t) / q₀ := by
    apply (le_div_iff₀ hqpos).mpr
    linarith [ht.1]
  have htbound : t ^ (-(1 - t) / q₀) ≤ t⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hexp
  have htail : (1 - t) ^ ((1 - t) / p₀) ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr ht.2).le (by linarith [ht.1])
      (div_nonneg (sub_pos.mpr ht.2).le hp₀.le)
  have hmiddle := marcinkiewiczFull_constants_le_max hC₀ hC₁ ⟨ht.1.le, ht.2.le⟩
  have htpos : 0 < t := ht.1
  have hsubpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hmax : 0 < max C₀ C₁ := hC₀.trans_le (le_max_left _ _)
  calc
    2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (1 - t) ^ ((1 - t) / p₀)
        ≤ (2 * t⁻¹ * max C₀ C₁) * 1 := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left htbound (by norm_num)) hmiddle
              (by positivity) (by positivity)) htail (by positivity) (by positivity)
    _ = 2 * max C₀ C₁ / t := by ring

/-- The normalized Case I constant is uniformly bounded near its infinite endpoint. -/
theorem marcinkiewiczFull_caseI_normalized_le_of_half_le {p₀ q₀ C₀ C₁ t : ℝ}
    (hp₀ : 0 < p₀) (hq₀ : 1 ≤ q₀) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hhalf : 1 / 2 ≤ t) :
    2 * t ^ (-(1 - t) / q₀) * (C₀ ^ (1 - t) * C₁ ^ t) *
        (1 - t) ^ ((1 - t) / p₀) ≤ 4 * max C₀ C₁ := by
  refine (marcinkiewiczFull_caseI_normalized_le hp₀ hq₀ hC₀ hC₁ ht).trans ?_
  apply (div_le_iff₀ ht.1).mpr
  have hmax : 0 ≤ max C₀ C₁ := hC₀.le.trans (le_max_left _ _)
  nlinarith [mul_le_mul_of_nonneg_right hhalf hmax]

/-- A `K / t` majorant gives the finite-endpoint clause in Case I. -/
theorem marcinkiewiczFull_top_endpoint_product_le {p₀ p : ℝ≥0∞}
    (hp₀ : 0 < p₀.toReal) {t B K : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hhalf : t ≤ 1 / 2) (hK : 0 ≤ K) (hB : B ≤ K / t)
    (hp : p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹) :
    B * |p.toReal - p₀.toReal| ≤ 2 * K * p₀.toReal := by
  have hdiff : 0 ≤ p.toReal - p₀.toReal :=
    sub_nonneg.mpr (marcinkiewiczFull_top_toReal_lt hp₀ ht hp).le
  rw [abs_of_nonneg hdiff]
  refine (mul_le_mul_of_nonneg_right hB hdiff).trans ?_
  rw [marcinkiewiczFull_top_toReal ht.2.le hp]
  have hidentity : K / t * (p₀.toReal / (1 - t) - p₀.toReal) =
      K * p₀.toReal / (1 - t) := by
    field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']
    ring
  rw [hidentity]
  apply (div_le_iff₀ (sub_pos.mpr ht.2)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hhalf (mul_nonneg hK hp₀.le)]

/-- A `K / t` majorant yields the right-neighborhood finite-endpoint clause of Case I. -/
theorem marcinkiewiczFull_top_endpoint_eventually {p₀ : ℝ≥0∞}
    (hp₀ : 0 < p₀.toReal) {B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, B t ≤ K / t) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : ℝ≥0∞,
      p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ → B t * |p.toReal - p₀.toReal| ≤ M := by
  refine ⟨2 * K * p₀.toReal, ?_⟩
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hhalf
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, by linarith⟩
  intro p hp
  exact marcinkiewiczFull_top_endpoint_product_le hp₀ ht' hhalf.le hK (hB t ht') hp

/-- An interior `K / t` majorant also stays bounded at the infinite endpoint of Case I. -/
theorem marcinkiewiczFull_top_endpoint_eventually_bounded {B : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hB : ∀ t ∈ Ioo (0 : ℝ) 1, B t ≤ K / t) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), B t ≤ M := by
  refine ⟨2 * K, ?_⟩
  have hlarge : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlarge] with t ht hhalf
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
  refine (hB t ht').trans ?_
  apply (div_le_iff₀ ht'.1).mpr
  nlinarith [mul_le_mul_of_nonneg_right hhalf.le hK]

/-- A `K / (1 - t)` majorant gives both endpoint clauses for the reflected Case I. -/
theorem marcinkiewiczFull_top_endpoints_eventually_mirror {p₁ : ℝ≥0∞}
    (hp₁ : 0 < p₁.toReal) {B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, B t ≤ K / (1 - t)) :
    (∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), B t ≤ M) ∧
    (∃ M : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ p : ℝ≥0∞,
      p⁻¹ = ENNReal.ofReal t * p₁⁻¹ → B t * |p.toReal - p₁.toReal| ≤ M) := by
  constructor
  · refine ⟨2 * K, ?_⟩
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hhalf
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, by linarith⟩
    refine (hB t ht').trans ?_
    apply (div_le_iff₀ (sub_pos.mpr ht'.2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hhalf.le hK]
  · refine ⟨2 * K * p₁.toReal, ?_⟩
    have hlarge : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlarge] with t ht hhalf
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
    have htc : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht'.2, by linarith [ht'.1]⟩
    intro p hp
    have hp' : p⁻¹ = ENNReal.ofReal (1 - (1 - t)) * p₁⁻¹ := by
      rw [show 1 - (1 - t) = t by ring]
      exact hp
    exact marcinkiewiczFull_top_endpoint_product_le hp₁ htc (by linarith) hK (hB t ht') hp'

/-- A reciprocal-distance majorant proves both endpoint clauses for finite input exponents. -/
theorem marcinkiewiczFull_finite_endpoints_eventually {p₀ p₁ : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp₀top : p₀ ≠ ∞) (hp₁top : p₁ ≠ ∞)
    {B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, B t ≤ K / (t * (1 - t))) :
    (∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : ℝ≥0∞,
      p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
        B t * |p.toReal - p₀.toReal| ≤ M) ∧
    (∃ M : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ p : ℝ≥0∞,
      p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
        B t * |p.toReal - p₁.toReal| ≤ M) := by
  have hp₀zero : p₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₀)
  have hp₁zero : p₁ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₁)
  have hp₀real : 0 < p₀.toReal := ENNReal.toReal_pos hp₀zero hp₀top
  have hp₁real : 0 < p₁.toReal := ENNReal.toReal_pos hp₁zero hp₁top
  constructor
  · refine ⟨2 * K * max p₀.toReal p₁.toReal * |p₁.toReal - p₀.toReal| / p₁.toReal, ?_⟩
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hhalf
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, by linarith⟩
    intro p hp
    have hpreal := marcinkiewiczFull_interpolation_toReal_pos hp₀ hp₁ (Or.inl hp₀top) ht' hp
    exact marcinkiewiczFull_finite_endpoint_product_le hp₀real hp₁real hpreal ht' hhalf.le
      hK (hB t ht')
      (marcinkiewiczFull_interpolation_toReal hp₀zero hp₁zero ⟨ht'.1.le, ht'.2.le⟩ hp)
  · refine ⟨2 * K * max p₁.toReal p₀.toReal * |p₀.toReal - p₁.toReal| / p₀.toReal, ?_⟩
    have hlarge : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlarge] with t ht hhalf
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
    have htc : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht'.2, by linarith [ht'.1]⟩
    intro p hp
    have hpreal := marcinkiewiczFull_interpolation_toReal_pos hp₀ hp₁ (Or.inl hp₀top) ht' hp
    have hrec := marcinkiewiczFull_interpolation_toReal hp₀zero hp₁zero ⟨ht'.1.le, ht'.2.le⟩ hp
    have hrec' : p.toReal⁻¹ = (1 - (1 - t)) * p₁.toReal⁻¹ + (1 - t) * p₀.toReal⁻¹ := by
      rw [hrec]
      ring
    have hB' : B t ≤ K / ((1 - t) * (1 - (1 - t))) := by
      convert hB t ht' using 1; ring
    exact marcinkiewiczFull_finite_endpoint_product_le hp₁real hp₀real hpreal htc
      (by linarith) hK hB' hrec'

/-- Folland's Case I estimate, with finite exponents written as positive real numbers. -/
theorem marcinkiewiczFull_bound_top_real
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p₀ p q₀ q : ℝ}
    (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀) (hp : p₀ < p) (hq : q₀ < q)
    (hscale : p * q₀ / p₀ = q) {C₀ C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    {T : (X → 𝕜) → (Y → 𝕜)}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ ∞ μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ ∞ μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ ∞ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT₀ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₀) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀)) ≤ C₀ * eLpNorm g
        (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g ∞ μ → eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g ∞ μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧
      eLpNorm (T f) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (2 * (q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) *
          (p₀ / p) ^ (q₀ / p₀) / (q - q₀)) ^ (1 / q)) *
            eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp0 : 0 < p := hp₀0.trans hp
  have hq₀0 : 0 < q₀ := hp₀0.trans_le hpq₀
  have hq0 : 0 < q := hq₀0.trans hq
  have hC₁0 : 0 < (C₁ : ℝ) := hC₁
  have hk : 0 < q - q₀ := sub_pos.mpr hq
  have hTf := (marcinkiewiczFull_top_decomposition hp₀0 hp zero_lt_one
    hT_meas hT_add hT₁ hf).1
  have hlevel (α : ℝ) (hα : 0 < α) :
      ν {y | 2 * α < ‖T f y‖} ≤
        ((C₀ : ℝ≥0∞) * eLpNorm (marcinkiewiczFull_gA (α / (C₁ : ℝ)) f)
          (ENNReal.ofReal p₀) μ / ENNReal.ofReal α) ^ q₀ := by
    have hA : 0 < α / (C₁ : ℝ) := div_pos hα hC₁0
    have hdec := marcinkiewiczFull_top_decomposition hp₀0 hp hA hT_meas hT_add hT₁ hf
    have hCA : (C₁ : ℝ) * (α / (C₁ : ℝ)) = α := by field_simp [hC₁0.ne']
    have htail : ν {y | 2 * α < ‖T f y‖} ≤
        ν {y | α < ‖T (marcinkiewiczFull_gA (α / (C₁ : ℝ)) f) y‖} := by
      apply measure_mono_ae
      filter_upwards [hdec.2.2.2.1, hdec.2.2.2.2] with y hadd hbound hy
      rw [hCA] at hbound
      linarith
    exact htail.trans (marcinkiewiczFull_distribution_le hq₀0
      (hT₀ (memLp_marcinkiewiczFull_gA hA hp₀0 hp hf)) hα)
  have hmoment := marcinkiewiczFull_gA_moment_bound hf.aestronglyMeasurable
    hp₀ hpq₀ hp hq hscale hC₁0
  have hpow := marcinkiewiczFull_norm_rpow_le_of_distribution hTf hq₀0 hq0 hlevel hmoment
  let K : ℝ := q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) *
    (p₀ / p) ^ (q₀ / p₀) / (q - q₀)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB : 0 ≤ 2 * K ^ (1 / q) := by positivity
  have hBpow : (2 * K ^ (1 / q)) ^ q = (2 : ℝ) ^ q * K := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hK _), ← Real.rpow_mul hK,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hCpow : (C₀ : ℝ≥0∞) ^ q₀ = ENNReal.ofReal ((C₀ : ℝ) ^ q₀) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C₀.coe_nonneg hq₀0.le]
  have hcoefficient : ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal q *
      (C₀ : ℝ≥0∞) ^ q₀ *
        ENNReal.ofReal ((p₀ / p) ^ (q₀ / p₀) * (C₁ : ℝ) ^ (q - q₀) / (q - q₀)) =
      ENNReal.ofReal (2 * K ^ (1 / q)) ^ q := by
    rw [ENNReal.ofReal_rpow_of_nonneg hB hq0.le, hBpow, hCpow]
    calc
      _ = ENNReal.ofReal ((2 : ℝ) ^ q * q * (C₀ : ℝ) ^ q₀ *
          ((p₀ / p) ^ (q₀ / p₀) * (C₁ : ℝ) ^ (q - q₀) / (q - q₀))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ q * K) := by
        congr 1
        dsimp only [K]
        ring
  have hnorm : eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * K ^ (1 / q)) * eLpNorm f (ENNReal.ofReal p) μ := by
    apply (ENNReal.rpow_le_rpow_iff hq0).mp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [← mul_assoc, hcoefficient] at hpow
    exact hpow
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf), hnorm⟩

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
  have hp₀top : p₀ ≠ ∞ := (lt_of_le_of_lt hpq₀ (lt_top_iff_ne_top.mpr hq₀)).ne
  have hp₀zero : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hq₀zero : q₀ ≠ 0 := (zero_lt_one.trans_le (hp₀.trans hpq₀)).ne'
  have hp₀pos := ENNReal.toReal_pos hp₀zero hp₀top
  have hq₀pos := ENNReal.toReal_pos hq₀zero hq₀
  have hpr := marcinkiewiczFull_top_toReal_lt hp₀pos ht hp
  have hqr := marcinkiewiczFull_top_toReal_lt hq₀pos ht hq
  have hptop : p ≠ ∞ := (ENNReal.toReal_pos_iff.mp (hp₀pos.trans hpr)).2.ne
  have hqtop : q ≠ ∞ := (ENNReal.toReal_pos_iff.mp (hq₀pos.trans hqr)).2.ne
  have hp₀r : 1 ≤ p₀.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) hp₀top).mpr hp₀
  have hpq₀r : p₀.toReal ≤ q₀.toReal :=
    (ENNReal.toReal_le_toReal hp₀top hq₀).mpr hpq₀
  have hscale : p.toReal * q₀.toReal / p₀.toReal = q.toReal := by
    simpa only [mul_div_assoc] using
      marcinkiewiczFull_top_degree hp₀pos.ne' hq₀pos.ne' ht hp hq
  have haux := marcinkiewiczFull_bound_top_real
    (μ := μ) (ν := ν) (T := T) hp₀r hpq₀r hpr hqr hscale hC₁
    (by simpa only [ENNReal.ofReal_toReal hp₀top] using hT_meas)
    (by simpa only [ENNReal.ofReal_toReal hp₀top] using hT_add)
    (by simpa only [ENNReal.ofReal_toReal hp₀top] using hT₀)
    hT₁ (by simpa only [ENNReal.ofReal_toReal hptop] using hf)
  simpa only [ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hqtop] using haux

/-- The intersection of two weak output spaces embeds into every intermediate strong space.
This is the normalized-input estimate used for the equal-input-exponent case of Theorem 6.28. -/
theorem marcinkiewiczFull_weak_intersection
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {g : Y → F} (hg : AEStronglyMeasurable g ν) {q₀ q q₁ : ℝ}
    (hq₀ : 0 < q₀) (hq₀q : q₀ < q) (hqq₁ : q < q₁) {C₀ C₁ : ℝ≥0}
    (h₀ : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖g y‖ₑ} ^ (1 / q₀)) ≤ C₀)
    (h₁ : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖g y‖ₑ} ^ (1 / q₁)) ≤ C₁) :
    MemLp g (ENNReal.ofReal q) ν ∧ eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * ((C₀ : ℝ) ^ q₀ / |q - q₀| +
        (C₁ : ℝ) ^ q₁ / |q - q₁|)) ^ (1 / q)) := by
  have hq : 0 < q := hq₀.trans hq₀q
  have hq₁ : 0 < q₁ := hq.trans hqq₁
  let D : ℝ → ℝ≥0∞ := fun a => ν {y | 2 * a < ‖g y‖}
  have htail {w : ℝ} (hw : 0 < w) {C : ℝ≥0}
      (hweak : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖g y‖ₑ} ^ (1 / w)) ≤ C)
      (a : ℝ) (ha : 0 < a) : D a ≤ (C : ℝ≥0∞) ^ w * (ENNReal.ofReal a) ^ (-w) := by
    have hmono : D a ≤ ν {y | a < ‖g y‖} :=
      measure_mono (fun y hy => by dsimp only [D, mem_ofPred_eq] at hy ⊢; linarith)
    refine hmono.trans ((marcinkiewiczFull_distribution_le hw hweak ha).trans_eq ?_)
    rw [ENNReal.div_rpow_of_nonneg _ _ hw.le, ENNReal.rpow_neg, div_eq_mul_inv]
  have hmoment := marcinkiewicz_lintegral_two_weak_bounds hq₀q hqq₁
    (htail hq₀ h₀) (htail hq₁ h₁)
  have hintegral : (∫⁻ a in Ioi (0 : ℝ),
      ν {y | ENNReal.ofReal (2 * a) < ‖g y‖ₑ} * ENNReal.ofReal (a ^ (q - 1))) =
      ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - 1) * D a := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    change 0 < a at ha
    have hset : {y | ENNReal.ofReal (2 * a) < ‖g y‖ₑ} = {y | 2 * a < ‖g y‖} := by
      ext y
      rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    rw [hset, ← ENNReal.ofReal_rpow_of_pos ha]
    exact mul_comm _ _
  have hpow : eLpNorm g (ENNReal.ofReal q) ν ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal q *
        ((C₀ : ℝ≥0∞) ^ q₀ * ENNReal.ofReal (1 / (q - q₀)) +
          (C₁ : ℝ≥0∞) ^ q₁ * ENNReal.ofReal (1 / (q₁ - q))) := by
    rw [marcinkiewiczFull_eLpNorm_layerCake_two hg hq, hintegral, ← mul_assoc]
    exact mul_le_mul_right hmoment _
  have hnorm := marcinkiewiczFull_root_two_coefficients hq₀ hq₁ hq
    (one_div_nonneg.mpr (sub_pos.mpr hq₀q).le)
    (one_div_nonneg.mpr (sub_pos.mpr hqq₁).le) hpow
  have habs₀ : |q - q₀| = q - q₀ := abs_of_pos (sub_pos.mpr hq₀q)
  have habs₁ : |q - q₁| = q₁ - q := by rw [abs_of_neg (sub_neg.mpr hqq₁), neg_sub]
  have hnorm' : eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * ((C₀ : ℝ) ^ q₀ / |q - q₀| +
        (C₁ : ℝ) ^ q₁ / |q - q₁|)) ^ (1 / q)) := by
    simpa only [habs₀, habs₁, div_eq_mul_inv, one_mul] using hnorm
  exact ⟨hnorm'.trans_lt ENNReal.ofReal_lt_top, hnorm'⟩

/-- A weak output bound and an essential-supremum bound imply every stronger finite norm.
This handles equal finite input exponents when the second output exponent is infinity. -/
theorem marcinkiewiczFull_weak_intersection_top
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {g : Y → F} (hg : AEStronglyMeasurable g ν) {q₀ q : ℝ}
    (hq₀ : 0 < q₀) (hq₀q : q₀ < q) {C₀ C₁ : ℝ≥0}
    (h₀ : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖g y‖ₑ} ^ (1 / q₀)) ≤ C₀)
    (h₁ : eLpNorm g ∞ ν ≤ C₁) :
    MemLp g (ENNReal.ofReal q) ν ∧ eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) /
        (q - q₀)) ^ (1 / q)) := by
  have hq : 0 < q := hq₀.trans hq₀q
  have hk : 0 < q - q₀ := sub_pos.mpr hq₀q
  let N : ℝ → ℝ≥0∞ := fun a => if a < (C₁ : ℝ) then 1 else 0
  have hlevel (a : ℝ) (ha : 0 < a) :
      ν {y | 2 * a < ‖g y‖} ≤ ((C₀ : ℝ≥0∞) * N a / ENNReal.ofReal a) ^ q₀ := by
    have hmono : ν {y | 2 * a < ‖g y‖} ≤ ν {y | a < ‖g y‖} :=
      measure_mono (fun y hy => by dsimp only [mem_ofPred_eq] at hy ⊢; linarith)
    by_cases hcut : a < (C₁ : ℝ)
    · simpa only [N, if_pos hcut, mul_one] using
        hmono.trans (marcinkiewiczFull_distribution_le hq₀ h₀ ha)
    · have htop : eLpNorm g ∞ ν ≤ ENNReal.ofReal a := by
        refine h₁.trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt hcut)
      rw [marcinkiewiczFull_distribution_eq_zero_of_top_le hg ha.le htop] at hmono
      simpa only [N, if_neg hcut, mul_zero, ENNReal.zero_div,
        ENNReal.zero_rpow_of_pos hq₀] using hmono
  have hmoment : (∫⁻ a in Ioi (0 : ℝ),
      (ENNReal.ofReal a) ^ (q - q₀ - 1) * N a ^ q₀) ≤
      ENNReal.ofReal ((C₁ : ℝ) ^ (q - q₀) / (q - q₀)) := by
    apply le_of_eq
    calc
      _ = ∫⁻ a in Ioi (0 : ℝ),
          (Iio (C₁ : ℝ)).indicator (fun a => (ENNReal.ofReal a) ^ (q - q₀ - 1)) a := by
        apply lintegral_congr
        intro a
        by_cases hcut : a < (C₁ : ℝ)
        · simp [N, hcut]
        · simp [N, hcut, ENNReal.zero_rpow_of_pos hq₀]
      _ = ∫⁻ a in Iio (C₁ : ℝ) ∩ Ioi (0 : ℝ),
          (ENNReal.ofReal a) ^ (q - q₀ - 1) := by
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      _ = ∫⁻ a in Ioo (0 : ℝ) (C₁ : ℝ), (ENNReal.ofReal a) ^ (q - q₀ - 1) := by
        have hs : Iio (C₁ : ℝ) ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) (C₁ : ℝ) := by
          ext a
          simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
        rw [hs]
      _ = _ := marcinkiewicz_lintegral_Ioo_rpow hk C₁.coe_nonneg
  have hpow := marcinkiewiczFull_norm_rpow_le_of_distribution hg hq₀ hq hlevel hmoment
  have hnorm := marcinkiewiczFull_root_two_coefficients (C₀ := C₀) (C₁ := 0)
    (a₀ := (C₁ : ℝ) ^ (q - q₀) / (q - q₀)) (a₁ := 0)
    hq₀ zero_lt_one hq (by positivity) le_rfl
    (by simpa only [ENNReal.ofReal_zero, mul_zero, add_zero, mul_assoc] using hpow)
  have hconstant : q * ((C₀ : ℝ) ^ q₀ * ((C₁ : ℝ) ^ (q - q₀) / (q - q₀))) =
      q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) / (q - q₀) := by ring
  simp only [mul_zero, add_zero, hconstant] at hnorm
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

end AnalysisBase.Lp
