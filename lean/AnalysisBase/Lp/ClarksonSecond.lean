/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Clarkson

/-!
# Clarkson's Second Inequality and Uniform Convexity of `Lᵖ` for `1 < p < ∞`

This module proves Clarkson's second inequality in the range `1 < p ≤ 2`, both
as a scalar inequality on `ℝ` and integrated on `Lp ℝ p μ`, and combines it
with the `p ≥ 2` case from `AnalysisBase.Lp.Clarkson` to establish uniform
convexity of `Lp ℝ p μ` for all `1 < p < ∞`.

## Main results

* `AnalysisBase.Lp.clarkson_second`: Clarkson's second inequality in `Lp ℝ p μ` for `1 < p ≤ 2`.
* `AnalysisBase.Lp.uniformConvexSpace_lp`: `Lp ℝ p μ` is uniformly convex for `1 < p < ∞`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Chapter 4, §4.3, Theorem 4.10 and Problem 20 (pp. 95, 198, 428–429).
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ## Scalar Clarkson's second inequality -/

/-- Monotonicity of `s ↦ (s + 1) ^ (q - 1) - (s - 1) ^ (q - 1)` on `[1, ∞)` for `q ≥ 2`. -/
private lemma rpow_add_one_sub_rpow_sub_one_le {q s₁ s₂ : ℝ} (hq2 : 2 ≤ q)
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) :
    (s₁ + 1) ^ (q - 1) - (s₁ - 1) ^ (q - 1) ≤ (s₂ + 1) ^ (q - 1) - (s₂ - 1) ^ (q - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  have hqm1 : 1 ≤ q - 1 := by linarith
  let h : ℝ → ℝ := fun s => (s + 1) ^ (q - 1) - (s - 1) ^ (q - 1)
  let h' : ℝ → ℝ := fun s =>
    1 * (q - 1) * (s + 1) ^ (q - 1 - 1) - 1 * (q - 1) * (s - 1) ^ (q - 1 - 1)
  have hderiv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt h (h' s) s := by
    intro s _
    have hd1 : HasDerivAt (fun x => x + 1) 1 s := (hasDerivAt_id s).add_const 1
    have hd2 : HasDerivAt (fun x => x - 1) 1 s := (hasDerivAt_id s).sub_const 1
    exact (hd1.rpow_const (Or.inr hqm1)).sub (hd2.rpow_const (Or.inr hqm1))
  have hcont : ContinuousOn h (Icc s₁ s₂) := by
    have hc1 : Continuous (fun s : ℝ => (s + 1) ^ (q - 1)) :=
      (continuous_id.add continuous_const).rpow_const (fun _ => Or.inr (by linarith))
    have hc2 : Continuous (fun s : ℝ => (s - 1) ^ (q - 1)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by linarith))
    exact (hc1.sub hc2).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt hcont hderiv
  have hc_ge : 1 ≤ c := hs₁.trans hc.1.le
  have hle_pow : (c - 1) ^ (q - 1 - 1) ≤ (c + 1) ^ (q - 1 - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hh'_nonneg : 0 ≤ h' c := by
    dsimp [h']
    nlinarith
  have hdiv_nonneg : 0 ≤ (h s₂ - h s₁) / (s₂ - s₁) := hslope ▸ hh'_nonneg
  have hsub_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
  have hsub_nonneg : 0 ≤ h s₂ - h s₁ :=
    ((div_nonneg_iff.mp hdiv_nonneg).resolve_right
      (not_and_of_not_right _ (not_le_of_gt hsub_pos))).1
  linarith

/-- Elementary inequality `(1 + t) ^ q + (1 - t) ^ q ≤ 2 * (1 + t ^ p) ^ (q - 1)` for `t ∈ [0, 1]`,
`1 < p ≤ 2`, and `q = p / (p - 1)`. -/
private lemma one_add_rpow_add_one_sub_rpow_le {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ (p / (p - 1)) + (1 - t) ^ (p / (p - 1)) ≤
      2 * (1 + t ^ p) ^ (p / (p - 1) - 1) := by
  set q : ℝ := p / (p - 1) with hq_def
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq2 : 2 ≤ q := by
    rw [hq_def, le_div_iff₀ hpm1_pos]
    linarith
  have hqm1_eq : q - 1 = 1 / (p - 1) := by
    rw [hq_def]
    field_simp [hpm1_pos.ne']
    ring
  have hp_mul_qm1 : p * (q - 1) = q := by
    rw [hqm1_eq, hq_def]
    ring
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · have hp_ne : p ≠ 0 := by linarith
    rw [add_zero, sub_zero, Real.one_rpow, Real.zero_rpow hp_ne, add_zero, Real.one_rpow]
    linarith
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
  · have hq_ne : q ≠ 0 := by linarith
    rw [sub_self, Real.zero_rpow hq_ne, add_zero, Real.one_rpow]
    have h2 : (1 + 1 : ℝ) ^ q = 2 * (1 + 1 : ℝ) ^ (q - 1) := by
      have : (1 + 1 : ℝ) = 2 := by ring
      rw [this, ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
      congr 1
      ring
    linarith
  set u : ℝ := t ^ p with hu_def
  have hu_pos : 0 < u := Real.rpow_pos_of_pos ht0_pos p
  have hu_lt_t : u < t := by
    calc
      t ^ p < t ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt ht0_pos ht1_lt hp1
      _ = t := Real.rpow_one t
  have hq1 : 1 ≤ q := by linarith
  let F : ℝ → ℝ := fun w => (1 + w) ^ q + (1 - w) ^ q
  let F' : ℝ → ℝ := fun w => 1 * q * (1 + w) ^ (q - 1) + (-1) * q * (1 - w) ^ (q - 1)
  let G : ℝ → ℝ := fun w => w ^ q
  let G' : ℝ → ℝ := fun w => q * w ^ (q - 1)
  have hF_cont : ContinuousOn F (Icc u t) := by
    have hc1 : Continuous (fun w : ℝ => (1 + w) ^ q) :=
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    have hc2 : Continuous (fun w : ℝ => (1 - w) ^ q) :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    exact (hc1.add hc2).continuousOn
  have hG_cont : ContinuousOn G (Icc u t) :=
    (continuous_id.rpow_const (fun _ => Or.inr (by linarith))).continuousOn
  have hF_deriv : ∀ w ∈ Ioo u t, HasDerivAt F (F' w) w := by
    intro w _
    have hd1 : HasDerivAt (fun x => 1 + x) 1 w := (hasDerivAt_id w).const_add 1
    have hd2 : HasDerivAt (fun x => 1 - x) (-1) w := (hasDerivAt_id w).const_sub 1
    exact (hd1.rpow_const (Or.inr hq1)).add (hd2.rpow_const (Or.inr hq1))
  have hG_deriv : ∀ w ∈ Ioo u t, HasDerivAt G (G' w) w :=
    fun w _ => Real.hasDerivAt_rpow_const (Or.inr hq1)
  obtain ⟨c, hc, hcmvt⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope F F' hu_lt_t hF_cont hF_deriv G G' hG_cont hG_deriv
  have hc_pos : 0 < c := hu_pos.trans hc.1
  have hc_lt1 : c < 1 := hc.2.trans ht1_lt
  have hcinv_ge1 : 1 ≤ c⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hc_pos]
    simpa using hc_lt1.le
  have hcinv_le_uinv : c⁻¹ ≤ u⁻¹ := (inv_le_inv₀ hc_pos hu_pos).mpr hc.1.le
  have hmono := rpow_add_one_sub_rpow_sub_one_le hq2 hcinv_ge1 hcinv_le_uinv
  have hrew : ∀ {w : ℝ}, 0 < w → w < 1 →
      (w⁻¹ + 1) ^ (q - 1) - (w⁻¹ - 1) ^ (q - 1) =
        ((1 + w) ^ (q - 1) - (1 - w) ^ (q - 1)) / w ^ (q - 1) := by
    intro w hw0 hw1
    have h1 : w⁻¹ + 1 = (1 + w) / w := by field_simp [hw0.ne']
    have h2 : w⁻¹ - 1 = (1 - w) / w := by field_simp [hw0.ne']
    rw [h1, h2, Real.div_rpow (by linarith) hw0.le, Real.div_rpow (by linarith) hw0.le,
      sub_div]
  rw [hrew hc_pos hc_lt1, hrew hu_pos (hu_lt_t.trans ht1_lt)] at hmono
  have htq_eq : t ^ q = u ^ (q - 1) := by
    rw [hu_def, ← Real.rpow_mul ht0, hp_mul_qm1]
  have hGt_sub_Gu : G t - G u = u ^ (q - 1) * (1 - u) := by
    dsimp [G]
    rw [htq_eq, show u ^ q = u ^ (q - 1 + 1) by ring_nf,
      Real.rpow_add_one hu_pos.ne' (q - 1)]
    ring
  have hGt_sub_Gu_pos : 0 < G t - G u := by
    rw [hGt_sub_Gu]
    exact mul_pos (Real.rpow_pos_of_pos hu_pos _) (by linarith)
  have hcq_pos : 0 < c ^ (q - 1) := Real.rpow_pos_of_pos hc_pos _
  have huq_pos : 0 < u ^ (q - 1) := Real.rpow_pos_of_pos hu_pos _
  have hF'_eq : F' c = q * ((1 + c) ^ (q - 1) - (1 - c) ^ (q - 1)) := by
    dsimp [F']
    ring
  have hcmvt' : F t - F u =
      (G t - G u) * (((1 + c) ^ (q - 1) - (1 - c) ^ (q - 1)) / c ^ (q - 1)) := by
    rw [← mul_div_assoc, eq_div_iff hcq_pos.ne']
    calc
      (F t - F u) * c ^ (q - 1) = (F t - F u) * G' c / q := by
        dsimp [G']
        field_simp [show q ≠ 0 by linarith]
      _ = (G t - G u) * F' c / q := by rw [← hcmvt]
      _ = (G t - G u) * ((1 + c) ^ (q - 1) - (1 - c) ^ (q - 1)) := by
        rw [hF'_eq]
        field_simp [show q ≠ 0 by linarith]
  have hFt_sub_Fu_le :
      F t - F u ≤ (1 - u) * ((1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)) := by
    calc
      F t - F u = (G t - G u) * (((1 + c) ^ (q - 1) - (1 - c) ^ (q - 1)) / c ^ (q - 1)) := hcmvt'
      _ ≤ (G t - G u) * (((1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)) / u ^ (q - 1)) :=
        mul_le_mul_of_nonneg_left hmono hGt_sub_Gu_pos.le
      _ = (1 - u) * ((1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)) := by
        rw [hGt_sub_Gu]
        field_simp [huq_pos.ne']
  have hFu_eq : F u = (1 + u) * (1 + u) ^ (q - 1) + (1 - u) * (1 - u) ^ (q - 1) := by
    dsimp [F]
    have h1 : (1 + u) ^ q = (1 + u) ^ (q - 1) * (1 + u) := by
      rw [← Real.rpow_add_one (by linarith) (q - 1)]
      ring_nf
    have h2 : (1 - u) ^ q = (1 - u) ^ (q - 1) * (1 - u) := by
      rw [← Real.rpow_add_one (by linarith) (q - 1)]
      ring_nf
    rw [h1, h2]
    ring
  linarith

/-- Scalar Clarkson's second inequality for nonnegative reals `0 ≤ b ≤ a`. -/
private lemma scalar_clarkson_second_of_nonneg_le {p a b : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    |(a + b) / 2| ^ (p / (p - 1)) + |(a - b) / 2| ^ (p / (p - 1)) ≤
      ((1 / 2) * a ^ p + (1 / 2) * b ^ p) ^ (1 / (p - 1)) := by
  set q : ℝ := p / (p - 1) with hq_def
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < q := div_pos (by linarith) hpm1_pos
  have hqm1_eq : q - 1 = 1 / (p - 1) := by
    rw [hq_def]
    field_simp [hpm1_pos.ne']
    ring
  have ha : 0 ≤ a := hb.trans hba
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := le_antisymm hba hb
    subst hb0
    rw [add_zero, sub_zero, zero_div, abs_zero, Real.zero_rpow hq_pos.ne', add_zero]
    positivity
  set t : ℝ := b / a with ht_def
  have ht0 : 0 ≤ t := div_nonneg hb ha_pos.le
  have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hba
  have h1 := one_add_rpow_add_one_sub_rpow_le hp1 hp2 ht0 ht1
  have ha2_pos : 0 ≤ (a / 2) ^ q := Real.rpow_nonneg (by linarith) q
  have hmul := mul_le_mul_of_nonneg_left h1 ha2_pos
  have hL1 : (a / 2) ^ q * (1 + t) ^ q = |(a + b) / 2| ^ q := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    have h_eq : a / 2 * (1 + t) = |(a + b) / 2| := by
      rw [abs_of_nonneg (by linarith), ht_def]
      field_simp [ha_pos.ne']
    rw [h_eq]
  have hL2 : (a / 2) ^ q * (1 - t) ^ q = |(a - b) / 2| ^ q := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    have h_eq : a / 2 * (1 - t) = |(a - b) / 2| := by
      rw [abs_of_nonneg (by linarith), ht_def]
      field_simp [ha_pos.ne']
    rw [h_eq]
  have hR : (a / 2) ^ q * (2 * (1 + t ^ p) ^ (q - 1)) =
      ((1 / 2) * a ^ p + (1 / 2) * b ^ p) ^ (1 / (p - 1)) := by
    have h2a : (a / 2) ^ q * 2 = (a ^ p / 2) ^ (q - 1) := by
      rw [Real.div_rpow ha_pos.le (by norm_num), Real.div_rpow (Real.rpow_nonneg ha_pos.le p)
        (by norm_num)]
      have hap : (a ^ p) ^ (q - 1) = a ^ q := by
        rw [← Real.rpow_mul ha_pos.le, hqm1_eq, hq_def]
        ring_nf
      have h2q : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) * 2 := by
        rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (q - 1)]
        ring_nf
      rw [hap, h2q]
      field_simp [show (2 : ℝ) ^ (q - 1) ≠ 0 by positivity]
    calc
      (a / 2) ^ q * (2 * (1 + t ^ p) ^ (q - 1))
          = ((a / 2) ^ q * 2) * (1 + t ^ p) ^ (q - 1) := by ring
      _ = (a ^ p / 2) ^ (q - 1) * (1 + t ^ p) ^ (q - 1) := by rw [h2a]
      _ = (a ^ p / 2 * (1 + t ^ p)) ^ (q - 1) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = ((1 / 2) * a ^ p + (1 / 2) * b ^ p) ^ (1 / (p - 1)) := by
        rw [hqm1_eq, ht_def, Real.div_rpow hb ha_pos.le]
        congr 1
        have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha_pos p).ne'
        field_simp [hap_ne]
  nlinarith [hmul, hL1, hL2, hR]

/-- Scalar Clarkson's second inequality for all real numbers `a, b`. -/
theorem scalar_clarkson_second {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    |(a + b) / 2| ^ (p / (p - 1)) + |(a - b) / 2| ^ (p / (p - 1)) ≤
      ((1 / 2) * |a| ^ p + (1 / 2) * |b| ^ p) ^ (1 / (p - 1)) := by
  set q : ℝ := p / (p - 1)
  have h_abs_symm :
      |(a + b) / 2| ^ q + |(a - b) / 2| ^ q =
        |(|a| + |b|) / 2| ^ q + |(|a| - |b|) / 2| ^ q := by
    have hsq1 : ((a + b) / 2) ^ 2 = ((|a| + |b|) / 2) ^ 2 ∧
        ((a - b) / 2) ^ 2 = ((|a| - |b|) / 2) ^ 2 ∨
        ((a + b) / 2) ^ 2 = ((|a| - |b|) / 2) ^ 2 ∧
        ((a - b) / 2) ^ 2 = ((|a| + |b|) / 2) ^ 2 := by
      rcases le_total 0 (a * b) with hab | hab
      · left
        have h_abs : |a| * |b| = a * b := by rw [← abs_mul, abs_of_nonneg hab]
        constructor
        · calc
            ((a + b) / 2) ^ 2 = (a ^ 2 + b ^ 2 + 2 * (a * b)) / 4 := by ring
            _ = (|a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|)) / 4 := by rw [sq_abs, sq_abs, h_abs]
            _ = ((|a| + |b|) / 2) ^ 2 := by ring
        · calc
            ((a - b) / 2) ^ 2 = (a ^ 2 + b ^ 2 - 2 * (a * b)) / 4 := by ring
            _ = (|a| ^ 2 + |b| ^ 2 - 2 * (|a| * |b|)) / 4 := by rw [sq_abs, sq_abs, h_abs]
            _ = ((|a| - |b|) / 2) ^ 2 := by ring
      · right
        have h_abs : |a| * |b| = -(a * b) := by rw [← abs_mul, abs_of_nonpos hab]
        constructor
        · calc
            ((a + b) / 2) ^ 2 = (a ^ 2 + b ^ 2 + 2 * (a * b)) / 4 := by ring
            _ = (|a| ^ 2 + |b| ^ 2 - 2 * (|a| * |b|)) / 4 := by
              rw [sq_abs, sq_abs, h_abs]; ring
            _ = ((|a| - |b|) / 2) ^ 2 := by ring
        · calc
            ((a - b) / 2) ^ 2 = (a ^ 2 + b ^ 2 - 2 * (a * b)) / 4 := by ring
            _ = (|a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|)) / 4 := by
              rw [sq_abs, sq_abs, h_abs]; ring
            _ = ((|a| + |b|) / 2) ^ 2 := by ring
    have habs_eq_of_sq : ∀ x y : ℝ, x ^ 2 = y ^ 2 → |x| = |y| := by
      intro x y h
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, h]
    rcases hsq1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [habs_eq_of_sq _ _ h1, habs_eq_of_sq _ _ h2]
    · rw [habs_eq_of_sq _ _ h1, habs_eq_of_sq _ _ h2, add_comm]
  rw [h_abs_symm]
  rcases le_total |b| |a| with hba | hab
  · exact scalar_clarkson_second_of_nonneg_le hp1 hp2 (abs_nonneg b) hba
  · have h_swap1 : |(|a| + |b|) / 2| = |(|b| + |a|) / 2| := by congr 1; ring
    have h_swap2 : |(|a| - |b|) / 2| = |(|b| - |a|) / 2| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [h_swap1, h_swap2, add_comm ((1 / 2) * |a| ^ p)]
    exact scalar_clarkson_second_of_nonneg_le hp1 hp2 (abs_nonneg a) hab

/-- Scalar Clarkson's second inequality in `1 / (q - 1) = p - 1` root form. -/
private lemma scalar_clarkson_second_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    (|(1 / 2 : ℝ) * (a + b)| ^ (p / (p - 1)) +
        |(1 / 2 : ℝ) * (a - b)| ^ (p / (p - 1))) ^ (p - 1) ≤
      (1 / 2) * |a| ^ p + (1 / 2) * |b| ^ p := by
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h1 : (1 / 2 : ℝ) * (a + b) = (a + b) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * (a - b) = (a - b) / 2 := by ring
  rw [h1, h2]
  have hsc := scalar_clarkson_second hp1 hp2 a b
  have h_nonneg : 0 ≤ |(a + b) / 2| ^ (p / (p - 1)) + |(a - b) / 2| ^ (p / (p - 1)) := by
    positivity
  have h_rhs_nonneg : 0 ≤ (1 / 2) * |a| ^ p + (1 / 2) * |b| ^ p := by positivity
  calc
    (|(a + b) / 2| ^ (p / (p - 1)) + |(a - b) / 2| ^ (p / (p - 1))) ^ (p - 1)
        ≤ (((1 / 2) * |a| ^ p + (1 / 2) * |b| ^ p) ^ (1 / (p - 1))) ^ (p - 1) :=
      Real.rpow_le_rpow h_nonneg hsc hpm1_pos.le
    _ = (1 / 2) * |a| ^ p + (1 / 2) * |b| ^ p := by
      rw [← Real.rpow_mul h_rhs_nonneg, one_div_mul_cancel hpm1_pos.ne', Real.rpow_one]

/-! ## Integrated Clarkson's second inequality on `Lp` -/

/-- Two-point Hölder inequality in linearized form for `s ≥ 1`. -/
private lemma mul_add_mul_le_rpow_add_rpow {s u v x y : ℝ}
    (hs : 1 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u ^ (s - 1) * x + v ^ (s - 1) * y ≤
      (u ^ s + v ^ s) ^ ((s - 1) / s) * (x ^ s + y ^ s) ^ (1 / s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · simp
  have hs_pos : 0 < s := by linarith
  have hsm1_pos : 0 < s - 1 := sub_pos.mpr hs_lt
  set A : ℝ := u ^ s + v ^ s with hA_def
  set B : ℝ := x ^ s + y ^ s with hB_def
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hu0 : u = 0 := by
      have hus : u ^ s = 0 := le_antisymm (by linarith [Real.rpow_nonneg hv s])
        (Real.rpow_nonneg hu s)
      exact (Real.rpow_eq_zero hu hs_pos.ne').mp hus
    have hv0 : v = 0 := by
      have hvs : v ^ s = 0 := le_antisymm (by linarith [Real.rpow_nonneg hu s])
        (Real.rpow_nonneg hv s)
      exact (Real.rpow_eq_zero hv hs_pos.ne').mp hvs
    rw [hu0, hv0, Real.zero_rpow hsm1_pos.ne', zero_mul, zero_mul, add_zero]
    positivity
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · have hx0 : x = 0 := by
      have hxs : x ^ s = 0 := le_antisymm (by linarith [Real.rpow_nonneg hy s])
        (Real.rpow_nonneg hx s)
      exact (Real.rpow_eq_zero hx hs_pos.ne').mp hxs
    have hy0 : y = 0 := by
      have hys : y ^ s = 0 := le_antisymm (by linarith [Real.rpow_nonneg hx s])
        (Real.rpow_nonneg hy s)
      exact (Real.rpow_eq_zero hy hs_pos.ne').mp hys
    rw [hx0, hy0, mul_zero, mul_zero, add_zero]
    positivity
  set w₁ : ℝ := (s - 1) / s
  set w₂ : ℝ := 1 / s
  have hw₁ : 0 ≤ w₁ := div_nonneg hsm1_pos.le hs_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hs_pos.le
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hs_pos.ne']
    ring
  have hamgm1 := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (div_nonneg (Real.rpow_nonneg hu s) hA_pos.le)
    (div_nonneg (Real.rpow_nonneg hx s) hB_pos.le) hw
  have hamgm2 := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (div_nonneg (Real.rpow_nonneg hv s) hA_pos.le)
    (div_nonneg (Real.rpow_nonneg hy s) hB_pos.le) hw
  have hrew_term : ∀ {z c : ℝ}, 0 ≤ z → 0 < c →
      (z ^ s / c) ^ w₁ = z ^ (s - 1) / c ^ w₁ := by
    intro z c hz hc
    rw [Real.div_rpow (Real.rpow_nonneg hz s) hc.le, ← Real.rpow_mul hz]
    congr 2
    dsimp [w₁]
    field_simp [hs_pos.ne']
  have hrew_term2 : ∀ {z c : ℝ}, 0 ≤ z → 0 < c →
      (z ^ s / c) ^ w₂ = z / c ^ w₂ := by
    intro z c hz hc
    rw [Real.div_rpow (Real.rpow_nonneg hz s) hc.le, ← Real.rpow_mul hz,
      mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  rw [hrew_term hu hA_pos, hrew_term2 hx hB_pos] at hamgm1
  rw [hrew_term hv hA_pos, hrew_term2 hy hB_pos] at hamgm2
  have hsum := add_le_add hamgm1 hamgm2
  have h_rhs_one : w₁ * (u ^ s / A) + w₂ * (x ^ s / B) +
      (w₁ * (v ^ s / A) + w₂ * (y ^ s / B)) = 1 := by
    calc
      w₁ * (u ^ s / A) + w₂ * (x ^ s / B) + (w₁ * (v ^ s / A) + w₂ * (y ^ s / B))
          = w₁ * ((u ^ s + v ^ s) / A) + w₂ * ((x ^ s + y ^ s) / B) := by ring
      _ = w₁ * 1 + w₂ * 1 := by rw [← hA_def, ← hB_def, div_self hA_pos.ne', div_self hB_pos.ne']
      _ = 1 := by linarith
  rw [h_rhs_one] at hsum
  have hAB_pos : 0 < A ^ w₁ * B ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  have h_lhs : (u ^ (s - 1) / A ^ w₁ * (x / B ^ w₂) + v ^ (s - 1) / A ^ w₁ * (y / B ^ w₂)) *
      (A ^ w₁ * B ^ w₂) = u ^ (s - 1) * x + v ^ (s - 1) * y := by
    have hA_ne : A ^ w₁ ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    have hB_ne : B ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
    field_simp [hA_ne, hB_ne]
  have hmul := mul_le_mul_of_nonneg_right hsum hAB_pos.le
  rwa [h_lhs, one_mul] at hmul

/-- Helper relating `∫⁻ a, ENNReal.ofReal (|H a| ^ p.toReal) ∂μ` to `‖H‖ ^ p.toReal`. -/
private lemma lintegral_ofReal_abs_rpow_eq {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (H : Lp ℝ p μ) :
    ∫⁻ a, ENNReal.ofReal (|H a| ^ p.toReal) ∂μ = ENNReal.ofReal (‖H‖ ^ p.toReal) := by
  have hp_ne_zero : p ≠ 0 := ( zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have h_congr : ∀ a, ENNReal.ofReal (|H a| ^ p.toReal) = ‖H a‖ₑ ^ p.toReal := by
    intro a
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  simp_rw [h_congr]
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp_pos,
    ← eLpNorm_eq_eLpNorm' hp_ne_zero hp_top (Lp.aestronglyMeasurable H),
    Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top H)]

/-- **Clarkson's second inequality**, for `1 < p ≤ 2`, in the form given by Brezis. The exponent
`p / (p - 1)` is the conjugate of `p`. -/
theorem clarkson_second {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≤ 2) (F G : Lp ℝ p μ) :
    ‖(1 / 2 : ℝ) • (F + G)‖ ^ (p.toReal / (p.toReal - 1)) +
        ‖(1 / 2 : ℝ) • (F - G)‖ ^ (p.toReal / (p.toReal - 1)) ≤
      ((1 / 2) * ‖F‖ ^ p.toReal + (1 / 2) * ‖G‖ ^ p.toReal) ^ (1 / (p.toReal - 1)) := by
  have hp_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  set pR : ℝ := p.toReal with hpR_def
  have hpR1 : 1 < pR := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    simpa using this
  have hpR2 : pR ≤ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    simpa using this
  have hpm1_pos : 0 < pR - 1 := sub_pos.mpr hpR1
  set s : ℝ := 1 / (pR - 1) with hs_def
  have hs1 : 1 ≤ s := by
    rw [hs_def, one_le_div hpm1_pos]
    linarith
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hpR_mul_s : pR * s = pR / (pR - 1) := by
    rw [hs_def]
    ring
  have h_one_div_s : 1 / s = pR - 1 := one_div_one_div (pR - 1)
  set H₁ : Lp ℝ p μ := (1 / 2 : ℝ) • (F + G)
  set H₂ : Lp ℝ p μ := (1 / 2 : ℝ) • (F - G)
  set u : ℝ := ‖H₁‖ ^ pR with hu_def
  set v : ℝ := ‖H₂‖ ^ pR with hv_def
  have hu : 0 ≤ u := Real.rpow_nonneg (norm_nonneg _) _
  have hv : 0 ≤ v := Real.rpow_nonneg (norm_nonneg _) _
  set S : ℝ := u ^ s + v ^ s with hS_def
  set R : ℝ := (1 / 2) * ‖F‖ ^ pR + (1 / 2) * ‖G‖ ^ pR with hR_def
  have hS_nonneg : 0 ≤ S := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hH₁_ae : H₁ =ᵐ[μ] fun a => (1 / 2 : ℝ) * (F a + G a) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (F + G), Lp.coeFn_add F G] with a ha1 ha2
    rw [ha1, Pi.smul_apply, ha2, Pi.add_apply, smul_eq_mul]
  have hH₂_ae : H₂ =ᵐ[μ] fun a => (1 / 2 : ℝ) * (F a - G a) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (F - G), Lp.coeFn_sub F G] with a ha1 ha2
    rw [ha1, Pi.smul_apply, ha2, Pi.sub_apply, smul_eq_mul]
  have h_pt_ae : ∀ᶠ a in ae μ,
      ENNReal.ofReal (u ^ (s - 1)) * ENNReal.ofReal (|H₁ a| ^ pR) +
          ENNReal.ofReal (v ^ (s - 1)) * ENNReal.ofReal (|H₂ a| ^ pR) ≤
        ENNReal.ofReal (S ^ ((s - 1) / s) * (1 / 2 : ℝ)) * ENNReal.ofReal (|F a| ^ pR) +
          ENNReal.ofReal (S ^ ((s - 1) / s) * (1 / 2 : ℝ)) * ENNReal.ofReal (|G a| ^ pR) := by
    filter_upwards [hH₁_ae, hH₂_ae] with a ha1 ha2
    have hx_nn : 0 ≤ |H₁ a| ^ pR := Real.rpow_nonneg (abs_nonneg _) _
    have hy_nn : 0 ≤ |H₂ a| ^ pR := Real.rpow_nonneg (abs_nonneg _) _
    have h_holder := mul_add_mul_le_rpow_add_rpow hs1 hu hv hx_nn hy_nn
    have h_clarkson : ((|H₁ a| ^ pR) ^ s + (|H₂ a| ^ pR) ^ s) ^ (1 / s) ≤
        (1 / 2) * |F a| ^ pR + (1 / 2) * |G a| ^ pR := by
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        hpR_mul_s, h_one_div_s, ha1, ha2]
      exact scalar_clarkson_second_rpow hpR1 hpR2 (F a) (G a)
    have h_comb : u ^ (s - 1) * |H₁ a| ^ pR + v ^ (s - 1) * |H₂ a| ^ pR ≤
        S ^ ((s - 1) / s) * (1 / 2) * |F a| ^ pR +
          S ^ ((s - 1) / s) * (1 / 2) * |G a| ^ pR := by
      calc
        u ^ (s - 1) * |H₁ a| ^ pR + v ^ (s - 1) * |H₂ a| ^ pR
            ≤ S ^ ((s - 1) / s) * ((|H₁ a| ^ pR) ^ s + (|H₂ a| ^ pR) ^ s) ^ (1 / s) := h_holder
        _ ≤ S ^ ((s - 1) / s) * ((1 / 2) * |F a| ^ pR + (1 / 2) * |G a| ^ pR) :=
          mul_le_mul_of_nonneg_left h_clarkson (Real.rpow_nonneg hS_nonneg _)
        _ = S ^ ((s - 1) / s) * (1 / 2) * |F a| ^ pR +
            S ^ ((s - 1) / s) * (1 / 2) * |G a| ^ pR := by ring
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h_comb
  have h_int := lintegral_mono_ae h_pt_ae
  have hm : ∀ (K : Lp ℝ p μ), AEMeasurable (fun a => ENNReal.ofReal (|K a| ^ pR)) μ := by
    intro K
    exact ((Lp.aestronglyMeasurable K).norm.aemeasurable.pow_const pR).ennreal_ofReal
  rw [lintegral_add_left' ((hm H₁).const_mul _),
    lintegral_add_left' ((hm F).const_mul _),
    lintegral_const_mul'' _ (hm H₁),
    lintegral_const_mul'' _ (hm H₂),
    lintegral_const_mul'' _ (hm F),
    lintegral_const_mul'' _ (hm G),
    lintegral_ofReal_abs_rpow_eq hp hp_top H₁,
    lintegral_ofReal_abs_rpow_eq hp hp_top H₂,
    lintegral_ofReal_abs_rpow_eq hp hp_top F,
    lintegral_ofReal_abs_rpow_eq hp hp_top G] at h_int
  repeat rw [← ENNReal.ofReal_mul (by positivity)] at h_int
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h_int
  have h_real_le : u ^ (s - 1) * u + v ^ (s - 1) * v ≤
      S ^ ((s - 1) / s) * (1 / 2) * ‖F‖ ^ pR + S ^ ((s - 1) / s) * (1 / 2) * ‖G‖ ^ pR :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_int
  have h_pow_self : ∀ {w : ℝ}, 0 ≤ w → w ^ (s - 1) * w = w ^ s := by
    intro w hw
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [mul_zero, Real.zero_rpow hs_pos.ne']
    · rw [← Real.rpow_add_one hw_pos.ne' (s - 1)]
      ring_nf
  have hS_le_SR : S ≤ S ^ ((s - 1) / s) * R := by
    calc
      S = u ^ (s - 1) * u + v ^ (s - 1) * v := by
        rw [hS_def, h_pow_self hu, h_pow_self hv]
      _ ≤ S ^ ((s - 1) / s) * (1 / 2) * ‖F‖ ^ pR + S ^ ((s - 1) / s) * (1 / 2) * ‖G‖ ^ pR :=
        h_real_le
      _ = S ^ ((s - 1) / s) * R := by rw [hR_def]; ring
  have hS_le_Rs : S ≤ R ^ s := by
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0]
      positivity
    · have hpow := Real.rpow_le_rpow hS_nonneg hS_le_SR hs_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hS_nonneg _) hR_nonneg,
        ← Real.rpow_mul hS_nonneg, div_mul_cancel₀ _ hs_pos.ne'] at hpow
      have hSs_eq : S ^ s = S ^ (s - 1) * S := by
        rw [← Real.rpow_add_one hS_pos.ne' (s - 1)]
        ring_nf
      rw [hSs_eq] at hpow
      exact le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos hS_pos _)
  have hu_s : u ^ s = ‖H₁‖ ^ (pR / (pR - 1)) := by
    rw [hu_def, ← Real.rpow_mul (norm_nonneg _), hpR_mul_s]
  have hv_s : v ^ s = ‖H₂‖ ^ (pR / (pR - 1)) := by
    rw [hv_def, ← Real.rpow_mul (norm_nonneg _), hpR_mul_s]
  rwa [hS_def, hu_s, hv_s] at hS_le_Rs

/-! ## Uniform convexity of `Lᵖ` for `1 < p < ∞` -/

/-- `Lᵖ` is uniformly convex for `1 < p ≤ 2`. -/
private theorem uniformConvexSpace_of_le_two {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≤ 2) :
    UniformConvexSpace (Lp ℝ p μ) where
  uniform_convex ε hε := by
    have hp_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
    set pR : ℝ := p.toReal with hpR_def
    have hpR1 : 1 < pR := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
      simpa using this
    have hpR_pos : 0 < pR := zero_lt_one.trans hpR1
    have hpm1_pos : 0 < pR - 1 := sub_pos.mpr hpR1
    set q : ℝ := pR / (pR - 1) with hq_def
    have hq_pos : 0 < q := div_pos hpR_pos hpm1_pos
    set ε' : ℝ := min ε 1 with hε'_def
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_le1 : ε' ≤ 1 := min_le_right _ _
    have hε'2_pos : 0 < ε' / 2 := by linarith
    have hε'2_lt1 : ε' / 2 < 1 := by linarith
    have hε'2q_lt1 : (ε' / 2) ^ q < 1 := by
      calc
        (ε' / 2) ^ q < (1 : ℝ) ^ q := Real.rpow_lt_rpow hε'2_pos.le hε'2_lt1 hq_pos
        _ = 1 := Real.one_rpow q
    have hdiff_pos : 0 < 1 - (ε' / 2) ^ q := sub_pos.mpr hε'2q_lt1
    have hdiff_lt1 : 1 - (ε' / 2) ^ q < 1 := by
      have : 0 < (ε' / 2) ^ q := Real.rpow_pos_of_pos hε'2_pos q
      linarith
    set δ : ℝ := 2 - 2 * (1 - (ε' / 2) ^ q) ^ (1 / q) with hδ_def
    have hδ_pos : 0 < δ := by
      have hroot_lt1 : (1 - (ε' / 2) ^ q) ^ (1 / q) < 1 := by
        calc
          (1 - (ε' / 2) ^ q) ^ (1 / q) < (1 : ℝ) ^ (1 / q) :=
            Real.rpow_lt_rpow hdiff_pos.le hdiff_lt1 (one_div_pos.mpr hq_pos)
          _ = 1 := Real.one_rpow _
      linarith
    refine ⟨δ, hδ_pos, ?_⟩
    intro F hF G hG hdist
    have hcl := clarkson_second hp hp2 F G
    have hF_pR : ‖F‖ ^ pR ≤ 1 := by
      calc
        ‖F‖ ^ pR ≤ (1 : ℝ) ^ pR := Real.rpow_le_rpow (norm_nonneg _) hF.le hpR_pos.le
        _ = 1 := Real.one_rpow _
    have hG_pR : ‖G‖ ^ pR ≤ 1 := by
      calc
        ‖G‖ ^ pR ≤ (1 : ℝ) ^ pR := Real.rpow_le_rpow (norm_nonneg _) hG.le hpR_pos.le
        _ = 1 := Real.one_rpow _
    have h_rhs_le1 : ((1 / 2) * ‖F‖ ^ pR + (1 / 2) * ‖G‖ ^ pR) ^ (1 / (pR - 1)) ≤ 1 := by
      calc
        ((1 / 2) * ‖F‖ ^ pR + (1 / 2) * ‖G‖ ^ pR) ^ (1 / (pR - 1))
            ≤ (1 : ℝ) ^ (1 / (pR - 1)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hpm1_pos.le)
        _ = 1 := Real.one_rpow _
    have h_norm_smul : ∀ (H : Lp ℝ p μ), ‖(1 / 2 : ℝ) • H‖ = ‖H‖ / 2 := by
      intro H
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [h_norm_smul, h_norm_smul] at hcl
    have hε'_le_sub : ε' / 2 ≤ ‖F - G‖ / 2 := by
      have : ε' ≤ ‖F - G‖ := (min_le_left _ _).trans hdist
      linarith
    have h_sub_q : (ε' / 2) ^ q ≤ (‖F - G‖ / 2) ^ q :=
      Real.rpow_le_rpow hε'2_pos.le hε'_le_sub hq_pos.le
    have h_add_q : (‖F + G‖ / 2) ^ q ≤ 1 - (ε' / 2) ^ q := by linarith
    have h_root := Real.rpow_le_rpow (by positivity) h_add_q (one_div_nonneg.mpr hq_pos.le)
    have h_lhs_simp : ((‖F + G‖ / 2) ^ q) ^ (1 / q) = ‖F + G‖ / 2 := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [h_lhs_simp] at h_root
    linarith

/-- `Lᵖ` is uniformly convex for `1 < p < ∞`. -/
theorem uniformConvexSpace_lp {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Lp ℝ p μ) := by
  rcases le_total p 2 with hp2 | hp2
  · exact uniformConvexSpace_of_le_two hp hp2
  · exact uniformConvexSpace_of_two_le hp2 hp_top

end AnalysisBase.Lp
