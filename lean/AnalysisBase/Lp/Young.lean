/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral

/-!
# Young's convolution inequality

This module proves Young's convolution inequality, first for an abelian measurable group `G`
equipped with a `σ`-finite translation- and negation-invariant measure `μ` (including all endpoint
exponents in `[1, ∞]`), and then specializes to Lebesgue measure on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`).

## Main results

* `AnalysisBase.Lp.young_convolution`: the same statement on the group.
* `AnalysisBase.Lp.young_convolution_euclidean`: for `1 ≤ p, q ≤ ∞` and `1 + r⁻¹ = p⁻¹ + q⁻¹`, if
  `f ∈ L^p(ℝ^d; ℝ)` and `g ∈ L^q(ℝ^d; F)` with `F` a real Banach space, then the convolution
  integral converges almost everywhere, `f ⋆ g ∈ L^r(ℝ^d; F)`, and
  `‖f ⋆ g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`.

Source: `LpSpaces/LpSpaces/YoungConvolution.lean` (Diogo Gomes, Apache 2.0). This file is modified
from it (generalized and refactored onto Mathlib). Source commit: `LpSpaces` commit `4bdceb6`
(2026-04-26). See `NOTICE.md`.
-/

open MeasureTheory
open scoped ENNReal Convolution

namespace AnalysisBase.Lp

/-- The `L¹ × L^p → L^p` case of Young's convolution inequality for measurable `[0, ∞]`-valued
functions on an abelian group with a `σ`-finite translation-invariant measure, proved via
Minkowski's integral inequality and translation invariance. -/
private lemma lintegral_convolution_Lp_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ y, f y ∂μ) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hF_meas : Measurable (Function.uncurry fun x y => f y * g (x - y)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  refine (lintegral_Lp_lintegral_le hp hF_meas).trans_eq ?_
  have h_inner : ∀ y, (∫⁻ x, (f y * g (x - y)) ^ p ∂μ) ^ (1 / p) =
      f y * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
    intro y
    have h_int : ∫⁻ x, (f y * g (x - y)) ^ p ∂μ = f y ^ p * ∫⁻ x, g x ^ p ∂μ := by
      calc ∫⁻ x, (f y * g (x - y)) ^ p ∂μ
          = ∫⁻ x, f y ^ p * g (x - y) ^ p ∂μ :=
            lintegral_congr fun _ => ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
        _ = f y ^ p * ∫⁻ x, g (x - y) ^ p ∂μ :=
            lintegral_const_mul _ ((hg.pow_const p).comp (measurable_id.sub_const y))
        _ = f y ^ p * ∫⁻ x, g x ^ p ∂μ := by
            rw [lintegral_sub_right_eq_self (fun x => g x ^ p) y]
    rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
  calc ∫⁻ y, (∫⁻ x, (f y * g (x - y)) ^ p ∂μ) ^ (1 / p) ∂μ
      = ∫⁻ y, f y * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) ∂μ := lintegral_congr h_inner
    _ = (∫⁻ y, f y ∂μ) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := lintegral_mul_const _ hf

/-- The symmetric `L^p × L¹ → L^p` case of Young's convolution inequality for measurable
`[0, ∞]`-valued functions, reduced to `lintegral_convolution_Lp_le` by `y ↦ x - y`. -/
private lemma lintegral_convolution_Lp_le_of_L1_right {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : G → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, g y ∂μ) := by
  have hswap : ∀ x, ∫⁻ y, f y * g (x - y) ∂μ = ∫⁻ y, g y * f (x - y) ∂μ := by
    intro x
    rw [← lintegral_sub_left_eq_self (fun y => f y * g (x - y)) x]
    exact lintegral_congr fun y => by rw [sub_sub_cancel, mul_comm]
  have hrw : ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ p ∂μ =
      ∫⁻ x, (∫⁻ y, g y * f (x - y) ∂μ) ^ p ∂μ :=
    lintegral_congr fun x => by rw [hswap x]
  rw [hrw, mul_comm]
  exact lintegral_convolution_Lp_le hg hf hp

/-- Three-factor Hölder inequality for `[0, ∞]`-valued functions with weights summing to `1`. -/
private lemma lintegral_mul_three_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F₁ F₂ F₃ : α → ℝ≥0∞} (hF₁ : AEMeasurable F₁ μ) (hF₂ : AEMeasurable F₂ μ)
    (hF₃ : AEMeasurable F₃ μ) {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ₃ : 0 ≤ θ₃)
    (hθ : θ₁ + θ₂ + θ₃ = 1) :
    ∫⁻ x, F₁ x ^ θ₁ * F₂ x ^ θ₂ * F₃ x ^ θ₃ ∂μ ≤
      (∫⁻ x, F₁ x ∂μ) ^ θ₁ * (∫⁻ x, F₂ x ∂μ) ^ θ₂ * (∫⁻ x, F₃ x ∂μ) ^ θ₃ := by
  let F : Fin 3 → α → ℝ≥0∞ := ![F₁, F₂, F₃]
  let θ : Fin 3 → ℝ := ![θ₁, θ₂, θ₃]
  have hF : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (F i) μ := by
    intro i _
    fin_cases i <;> assumption
  have hθ_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ θ i := by
    intro i _
    fin_cases i <;> assumption
  have hθ_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), θ i = 1 := by
    simpa [Fin.sum_univ_three, θ, add_assoc] using hθ
  have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ hF hθ_sum hθ_nonneg
  simpa [Fin.prod_univ_three, F, θ, mul_assoc] using h

/-- Pointwise three-factor decomposition `u * v = (u^p * v^q)^{1/r} * (u^p)^{1/p - 1/r} *
(v^q)^{1/q - 1/r}` on `[0, ∞]` for `0 < p ≤ r` and `0 < q ≤ r`. -/
private lemma ennreal_conv_decomp (u v : ℝ≥0∞) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpr : p ≤ r) (hqr : q ≤ r) :
    u * v =
      (u ^ p * v ^ q) ^ (1 / r) * (u ^ p) ^ (1 / p - 1 / r) * (v ^ q) ^ (1 / q - 1 / r) := by
  have h1r : 0 ≤ 1 / r := one_div_nonneg.mpr hr.le
  have hpr' : 0 ≤ 1 / p - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr)
  have hqr' : 0 ≤ 1 / q - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hq hqr)
  calc u * v
      = (u ^ p) ^ (1 / p) * (v ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    _ = ((u ^ p) ^ (1 / r) * (u ^ p) ^ (1 / p - 1 / r)) *
          ((v ^ q) ^ (1 / r) * (v ^ q) ^ (1 / q - 1 / r)) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1r hpr',
          ← ENNReal.rpow_add_of_nonneg _ _ h1r hqr', add_sub_cancel, add_sub_cancel]
    _ = ((u ^ p) ^ (1 / r) * (v ^ q) ^ (1 / r)) *
          (u ^ p) ^ (1 / p - 1 / r) * (v ^ q) ^ (1 / q - 1 / r) := by ring
    _ = (u ^ p * v ^ q) ^ (1 / r) * (u ^ p) ^ (1 / p - 1 / r) * (v ^ q) ^ (1 / q - 1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1r]

/-- Young's convolution inequality for measurable `[0, ∞]`-valued functions and finite real
exponents `1 ≤ p, q, r` satisfying `1 + 1 / r = 1 / p + 1 / q`. -/
private lemma lintegral_convolution_young_of_finite {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : G → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 + 1 / r = 1 / p + 1 / q) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, g y ^ q ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · have hqr_inv : 1 / r = 1 / q := by linarith [div_one (1 : ℝ)]
    have hqr : q = r := by simpa only [one_div, inv_inj] using hqr_inv.symm
    subst hqr
    simpa [ENNReal.rpow_one] using lintegral_convolution_Lp_le hf hg hr
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · have hpr_inv : 1 / r = 1 / p := by linarith [div_one (1 : ℝ)]
    have hpr : p = r := by simpa only [one_div, inv_inj] using hpr_inv.symm
    subst hpr
    simpa [ENNReal.rpow_one] using lintegral_convolution_Lp_le_of_L1_right hf hg hr
  have hpr : p ≤ r := by
    have h1q : 1 / q < 1 := (div_lt_one hq_pos).mpr hq_lt
    exact (one_div_le_one_div hr_pos hp_pos).mp (by linarith)
  have hqr : q ≤ r := by
    have h1p : 1 / p < 1 := (div_lt_one hp_pos).mpr hp_lt
    exact (one_div_le_one_div hr_pos hq_pos).mp (by linarith)
  have h1r : 0 ≤ 1 / r := one_div_nonneg.mpr hr_pos.le
  have hθ₂ : 0 ≤ 1 / p - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hpr)
  have hθ₃ : 0 ≤ 1 / q - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hqr)
  have hθ_sum : 1 / r + (1 / p - 1 / r) + (1 / q - 1 / r) = 1 := by linarith
  have h_ptwise : ∀ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ≤
      ((∫⁻ y, f y ^ p ∂μ) ^ (r / p - 1) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q - 1)) *
        ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ := by
    intro x
    have hg_shift : Measurable fun y => g (x - y) := hg.comp (measurable_const.sub measurable_id)
    have h_decomp : ∫⁻ y, f y * g (x - y) ∂μ =
        ∫⁻ y, (f y ^ p * g (x - y) ^ q) ^ (1 / r) *
          (f y ^ p) ^ (1 / p - 1 / r) * (g (x - y) ^ q) ^ (1 / q - 1 / r) ∂μ :=
      lintegral_congr fun y => ennreal_conv_decomp (f y) (g (x - y)) hp_pos hq_pos hr_pos hpr hqr
    have h_holder := lintegral_mul_three_pow_le (μ := μ)
      (F₁ := fun y => f y ^ p * g (x - y) ^ q)
      (((hf.pow_const p).mul (hg_shift.pow_const q)).aemeasurable)
      (hf.pow_const p).aemeasurable (hg_shift.pow_const q).aemeasurable
      h1r hθ₂ hθ₃ hθ_sum
    rw [← h_decomp, lintegral_sub_left_eq_self (fun y => g y ^ q) x] at h_holder
    refine (ENNReal.rpow_le_rpow h_holder hr_pos.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
    have hexp_p : (1 / p - 1 / r) * r = r / p - 1 := by
      rw [sub_mul, one_div_mul_cancel hr_pos.ne', one_div_mul_eq_div]
    have hexp_q : (1 / q - 1 / r) * r = r / q - 1 := by
      rw [sub_mul, one_div_mul_cancel hr_pos.ne', one_div_mul_eq_div]
    rw [hexp_p, hexp_q]
    ring
  have hK_meas : Measurable (Function.uncurry fun x y => f y ^ p * g (x - y) ^ q) :=
    ((hf.comp measurable_snd).pow_const p).mul
      ((hg.comp (measurable_fst.sub measurable_snd)).pow_const q)
  have h_tonelli : ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ ∂μ =
      (∫⁻ y, f y ^ p ∂μ) * (∫⁻ y, g y ^ q ∂μ) := by
    rw [lintegral_lintegral_swap hK_meas.aemeasurable]
    have h_in : ∀ y, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂μ = f y ^ p * ∫⁻ x, g x ^ q ∂μ := by
      intro y
      have hgq_shift : Measurable fun x => g (x - y) ^ q :=
        (hg.comp (measurable_id.sub_const y)).pow_const q
      rw [lintegral_const_mul _ hgq_shift, lintegral_sub_right_eq_self (fun x => g x ^ q) y]
    rw [lintegral_congr h_in, lintegral_mul_const _ (hf.pow_const p)]
  have h_rpow_bd : ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (r / p) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q) := by
    have hK_int : Measurable fun x => ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ :=
      hK_meas.lintegral_prod_right'
    calc ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ
        ≤ ∫⁻ x, ((∫⁻ y, f y ^ p ∂μ) ^ (r / p - 1) *
            (∫⁻ y, g y ^ q ∂μ) ^ (r / q - 1)) *
            ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ ∂μ := lintegral_mono h_ptwise
      _ = ((∫⁻ y, f y ^ p ∂μ) ^ (r / p - 1) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q - 1)) *
            ((∫⁻ y, f y ^ p ∂μ) * (∫⁻ y, g y ^ q ∂μ)) := by
          rw [lintegral_const_mul _ hK_int, h_tonelli]
      _ = (∫⁻ y, f y ^ p ∂μ) ^ (r / p) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q) := by
          have hrp_nn : 0 ≤ r / p - 1 := sub_nonneg.mpr ((one_le_div hp_pos).mpr hpr)
          have hrq_nn : 0 ≤ r / q - 1 := sub_nonneg.mpr ((one_le_div hq_pos).mpr hqr)
          set A := ∫⁻ y, f y ^ p ∂μ
          set B := ∫⁻ y, g y ^ q ∂μ
          calc (A ^ (r / p - 1) * B ^ (r / q - 1)) * (A * B)
              = (A ^ (r / p - 1) * A ^ (1 : ℝ)) * (B ^ (r / q - 1) * B ^ (1 : ℝ)) := by
                rw [ENNReal.rpow_one, ENNReal.rpow_one]
                ring
            _ = A ^ (r / p) * B ^ (r / q) := by
                rw [← ENNReal.rpow_add_of_nonneg _ _ hrp_nn zero_le_one,
                  ← ENNReal.rpow_add_of_nonneg _ _ hrq_nn zero_le_one,
                  sub_add_cancel, sub_add_cancel]
  refine (ENNReal.rpow_le_rpow h_rpow_bd h1r).trans_eq ?_
  have hrp_cancel : r / p * (1 / r) = 1 / p := by field_simp
  have hrq_cancel : r / q * (1 / r) = 1 / q := by field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1r, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    hrp_cancel, hrq_cancel]

/-- Extract finite real exponent bounds and Young's relation from `1 + r⁻¹ = p⁻¹ + q⁻¹` when
`r ≠ ⊤`. -/
private lemma young_exponents_toReal {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) (hr_top : r ≠ ⊤) :
    p ≠ 0 ∧ p ≠ ⊤ ∧ q ≠ 0 ∧ q ≠ ⊤ ∧ r ≠ 0 ∧
      1 ≤ p.toReal ∧ 1 ≤ q.toReal ∧ 1 ≤ r.toReal ∧
      1 + 1 / r.toReal = 1 / p.toReal + 1 / q.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hpinv_le : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  have hqinv_le : q⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hq
  have hrinv_le : r⁻¹ ≤ 1 := by
    have hle : 1 + r⁻¹ ≤ 1 + 1 := hpqr.trans_le (add_le_add hpinv_le hqinv_le)
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle
  have hr : 1 ≤ r := ENNReal.inv_le_inv.mp (by simpa using hrinv_le)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp_top : p ≠ ⊤ := by
    rintro rfl
    have hle : 1 + r⁻¹ ≤ 1 + 0 := by simpa using hpqr.trans_le (by simpa using hqinv_le)
    have hr0' : r⁻¹ ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle
    exact hr_top (ENNReal.inv_eq_zero.mp (le_antisymm hr0' zero_le))
  have hq_top : q ≠ ⊤ := by
    rintro rfl
    have hle : 1 + r⁻¹ ≤ 1 + 0 := by simpa using hpqr.trans_le (by simpa using hpinv_le)
    have hr0' : r⁻¹ ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle
    exact hr_top (ENNReal.inv_eq_zero.mp (le_antisymm hr0' zero_le))
  have hp_real : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hq_real : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq
  have hr_real : 1 ≤ r.toReal := by
    simpa using ENNReal.toReal_mono hr_top hr
  have hpqr_real : 1 + 1 / r.toReal = 1 / p.toReal + 1 / q.toReal := by
    have h := congrArg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    simpa only [one_div] using h
  exact ⟨hp0, hp_top, hq0, hq_top, hr0, hp_real, hq_real, hr_real, hpqr_real⟩

/-- Young's convolution inequality on an abelian group with a `σ`-finite measure invariant under
translation and reflection, including all endpoints. -/
theorem young_convolution {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {f : G → ℝ} {g : G → F} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    (∀ᵐ x ∂μ, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) μ) ∧
      MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r μ ∧
      eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hconv_meas : AEStronglyMeasurable (f ⋆[L, μ] g) μ :=
    hf.aestronglyMeasurable.convolution L hg.aestronglyMeasurable
  by_cases hr_top : r = ⊤
  · subst hr_top
    have : p.HolderConjugate q := ENNReal.holderConjugate_iff.mpr (by simpa using hpqr.symm)
    have hexists : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ :=
      Filter.Eventually.of_forall (ConvolutionExists.of_memLp_memLp L hf hg)
    have hbound : eLpNorm (f ⋆[L, μ] g) ⊤ μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
      rw [eLpNorm_exponent_top hconv_meas]
      refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
      refine (enorm_convolution_le (p := p) (q := q) L
        hf.aestronglyMeasurable hg.aestronglyMeasurable x).trans ?_
      calc ‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ
          ≤ 1 * eLpNorm f p μ * eLpNorm g q μ := by
            gcongr
            exact ContinuousLinearMap.opENorm_lsmul_le
        _ = eLpNorm f p μ * eLpNorm g q μ := by rw [one_mul]
    have hmem : MemLp (f ⋆[L, μ] g) ⊤ μ :=
      hbound.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
    exact ⟨hexists, hmem, hbound⟩
  · obtain ⟨hp0, hp_top, hq0, hq_top, hr0, hp', hq', hr', hpqr'⟩ :=
      young_exponents_toReal hp hq hpqr hr_top
    have hr'_pos : 0 < r.toReal := zero_lt_one.trans_le hr'
    have hφ_ae : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.aestronglyMeasurable.enorm
    have hψ_ae : AEMeasurable (fun x => ‖g x‖ₑ) μ := hg.aestronglyMeasurable.enorm
    let φ : G → ℝ≥0∞ := hφ_ae.mk (fun x => ‖f x‖ₑ)
    let ψ : G → ℝ≥0∞ := hψ_ae.mk (fun x => ‖g x‖ₑ)
    have hφ_meas : Measurable φ := hφ_ae.measurable_mk
    have hψ_meas : Measurable ψ := hψ_ae.measurable_mk
    have hφ_eq : (fun x => ‖f x‖ₑ) =ᵐ[μ] φ := hφ_ae.ae_eq_mk
    have hψ_eq : (fun x => ‖g x‖ₑ) =ᵐ[μ] ψ := hψ_ae.ae_eq_mk
    let H : G → ℝ≥0∞ := fun x => ∫⁻ y, φ y * ψ (x - y) ∂μ
    have hH_meas : Measurable H :=
      ((hφ_meas.comp measurable_snd).mul
        (hψ_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    have hH_eq : ∀ x, ∫⁻ y, ‖L (f y) (g (x - y))‖ₑ ∂μ = H x := by
      intro x
      have hmp := μ.measurePreserving_sub_left x
      have hψ_shift : (fun y => ‖g (x - y)‖ₑ) =ᵐ[μ] fun y => ψ (x - y) :=
        hmp.quasiMeasurePreserving.ae_eq_comp hψ_eq
      refine lintegral_congr_ae ?_
      filter_upwards [hφ_eq, hψ_shift] with y hyf hyg
      simp only [L, ContinuousLinearMap.lsmul_apply, enorm_smul, hyf, hyg]
    have hφ_norm : (∫⁻ y, φ y ^ p.toReal ∂μ) ^ (1 / p.toReal) = eLpNorm f p μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable]
      congr 1
      exact lintegral_congr_ae (hφ_eq.symm.mono fun y hy => by dsimp only; rw [hy])
    have hψ_norm : (∫⁻ y, ψ y ^ q.toReal ∂μ) ^ (1 / q.toReal) = eLpNorm g q μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hg.aestronglyMeasurable]
      congr 1
      exact lintegral_congr_ae (hψ_eq.symm.mono fun y hy => by dsimp only; rw [hy])
    have hH_young : (∫⁻ x, H x ^ r.toReal ∂μ) ^ (1 / r.toReal) ≤
        eLpNorm f p μ * eLpNorm g q μ := by
      rw [← hφ_norm, ← hψ_norm]
      exact lintegral_convolution_young_of_finite hφ_meas hψ_meas hp' hq' hr' hpqr'
    have hbound : eLpNorm (f ⋆[L, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top hconv_meas]
      refine (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
        (one_div_nonneg.mpr hr'_pos.le)).trans hH_young
      refine ENNReal.rpow_le_rpow ?_ hr'_pos.le
      exact (enorm_integral_le_lintegral_enorm _).trans_eq (hH_eq x)
    have hrhs_lt : eLpNorm f p μ * eLpNorm g q μ < ⊤ :=
      ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top
    have hmem : MemLp (f ⋆[L, μ] g) r μ := hbound.trans_lt hrhs_lt
    have hexists : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
      have hHr_root_lt : (∫⁻ x, H x ^ r.toReal ∂μ) ^ (1 / r.toReal) < ⊤ :=
        hH_young.trans_lt hrhs_lt
      have hHr_lt : ∫⁻ x, H x ^ r.toReal ∂μ < ⊤ := by
        have hpow := ENNReal.rpow_lt_top_of_nonneg hr'_pos.le hHr_root_lt.ne
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr'_pos.ne', ENNReal.rpow_one] at hpow
      filter_upwards [ae_lt_top (hH_meas.pow_const r.toReal) hHr_lt.ne] with x hx
      have hHx_lt : H x < ⊤ := by
        have hpow := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr'_pos.le) hx.ne
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one] at hpow
      refine ⟨hf.aestronglyMeasurable.convolution_integrand_snd L hg.aestronglyMeasurable x, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, hH_eq x]
      exact hHx_lt
    exact ⟨hexists, hmem, hbound⟩

/-- **Young's convolution inequality** on `ℝ^d`, including the endpoints: the convolution integral
converges at almost every point, the result lies in `L^r`, and its norm is at most the product of
the norms. -/
theorem young_convolution_euclidean {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    (∀ᵐ x, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r volume ∧
      eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r volume ≤
        eLpNorm f p volume * eLpNorm g q volume :=
  young_convolution hp hq hpqr hf hg

end AnalysisBase.Lp
