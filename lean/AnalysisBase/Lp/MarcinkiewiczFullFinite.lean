/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Lp.MarcinkiewiczFullTruncation

/-!
# Integral estimates for full Marcinkiewicz interpolation

These are the Minkowski and power-integral steps in Folland's Theorem 6.28.
The power-integral calculations are adapted from `Marcinkiewicz.lean` and
`MarcinkiewiczTop.lean`.
All exchanges below involve restricted Lebesgue measures on the real line;
no finiteness hypothesis on the operator's source or target measure is used.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- The power integral used after Minkowski in Folland's equation (6.34). -/
lemma marcinkiewicz_lintegral_Ioo_rpow {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    ∫⁻ a in Ioo (0 : ℝ) c, (ENNReal.ofReal a) ^ (k - 1) =
      ENNReal.ofReal (c ^ k / k) := by
  have hint : IntervalIntegrable (fun a : ℝ => a ^ (k - 1)) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_Ioc : IntegrableOn (fun a : ℝ => a ^ (k - 1)) (Ioc 0 c) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp hint
  have hnonneg : ∀ᵐ a ∂(volume.restrict (Ioc (0 : ℝ) c)), 0 ≤ a ^ (k - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact Real.rpow_nonneg ha.1.le _
  calc
    ∫⁻ a in Ioo (0 : ℝ) c, (ENNReal.ofReal a) ^ (k - 1) =
        ∫⁻ a in Ioo (0 : ℝ) c, ENNReal.ofReal (a ^ (k - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
      exact ENNReal.ofReal_rpow_of_pos ha.1
    _ = ENNReal.ofReal (c ^ k / k) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnonneg,
        ← intervalIntegral.integral_of_le hc, integral_rpow (Or.inl (by linarith))]
      rw [show k - 1 + 1 = k by ring, Real.zero_rpow hk.ne', sub_zero]

/-- Folland's Minkowski step and the integral over `0 < α < c β`, for a general cutoff.
The exponent `r` is `qⱼ / pⱼ`, and `k` is the positive difference of output exponents. -/
lemma marcinkiewicz_minkowski_Iio {r k : ℝ} (hr : 1 ≤ r) (hk : 0 < k)
    {c : ℝ → ℝ} (hc : Measurable c) (hc0 : ∀ b, 0 ≤ c b)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ), if a < c b then W b else 0) ^ r ≤
      (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((c b) ^ k / k) ^ (1 / r) * W b) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let F : ℝ → ℝ → ℝ≥0∞ := fun a b =>
    if a < c b then (ENNReal.ofReal a) ^ ((k - 1) / r) * W b else 0
  have hF : Measurable (Function.uncurry F) := by
    exact Measurable.ite (measurableSet_lt measurable_fst (hc.comp measurable_snd))
      ((measurable_fst.ennreal_ofReal.pow_const _).mul (hW.comp measurable_snd))
      measurable_const
  have hrow (a : ℝ) :
      ∫⁻ b in Ioi (0 : ℝ), F a b = (ENNReal.ofReal a) ^ ((k - 1) / r) *
        ∫⁻ b in Ioi (0 : ℝ), if a < c b then W b else 0 := by
    rw [← lintegral_const_mul _
      (Measurable.ite (measurableSet_lt measurable_const hc) hW measurable_const)]
    apply lintegral_congr
    intro b
    by_cases hab : a < c b <;> simp [F, hab]
  have hcol (b : ℝ) :
      ∫⁻ a in Ioi (0 : ℝ), F a b ^ r =
        ENNReal.ofReal ((c b) ^ k / k) * W b ^ r := by
    have hset : Ioo (0 : ℝ) (c b) = Iio (c b) ∩ Ioi (0 : ℝ) := by
      ext a
      simp [and_comm]
    calc
      ∫⁻ a in Ioi (0 : ℝ), F a b ^ r =
          ∫⁻ a in Ioo (0 : ℝ) (c b), (ENNReal.ofReal a) ^ (k - 1) * W b ^ r := by
        rw [hset, ← Measure.restrict_restrict measurableSet_Iio,
          ← lintegral_indicator measurableSet_Iio]
        apply lintegral_congr
        intro a
        by_cases hab : a < c b
        · simp only [F, hab, ite_true, mem_Iio, indicator_of_mem]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hr0.ne']
        · simp [F, hab, ENNReal.zero_rpow_of_pos hr0]
      _ = (∫⁻ a in Ioo (0 : ℝ) (c b), (ENNReal.ofReal a) ^ (k - 1)) * W b ^ r :=
        lintegral_mul_const _ (measurable_id.ennreal_ofReal.pow_const _)
      _ = ENNReal.ofReal ((c b) ^ k / k) * W b ^ r := by
        rw [marcinkiewicz_lintegral_Ioo_rpow hk (hc0 b)]
  have hM := lintegral_Lp_lintegral_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ))) hr hF
  have hMpow := ENNReal.rpow_le_rpow hM hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hMpow
  calc
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ), if a < c b then W b else 0) ^ r =
        ∫⁻ a in Ioi (0 : ℝ), (∫⁻ b in Ioi (0 : ℝ), F a b) ^ r := by
      apply lintegral_congr
      intro a
      rw [hrow, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr0.ne']
    _ ≤ (∫⁻ b in Ioi (0 : ℝ), (∫⁻ a in Ioi (0 : ℝ), F a b ^ r) ^ (1 / r)) ^ r :=
      hMpow
    _ = (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((c b) ^ k / k) ^ (1 / r) * W b) ^ r := by
      congr 1
      apply lintegral_congr
      intro b
      rw [hcol, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- The positive-power tail estimate in Folland's Case I, before inserting the
distribution function and its weight. -/
lemma marcinkiewicz_tail_minkowski {r k d : ℝ} (hr : 1 ≤ r) (hk : 0 < k)
    (hd : 0 < d) {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (a / d), W b) ^ r ≤
      ENNReal.ofReal (d ^ k / k) *
        (∫⁻ b in Ioi (0 : ℝ), (ENNReal.ofReal b) ^ (k / r) * W b) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hbase := marcinkiewicz_minkowski_Iio hr hk
    (c := fun b => d * max b 0) (measurable_const.mul (measurable_id.max measurable_const))
    (fun b => mul_nonneg hd.le (le_max_right b 0)) hW
  have hcut (a : ℝ) (ha : 0 < a) :
      (∫⁻ b in Ioi (0 : ℝ), if a < d * max b 0 then W b else 0) =
        ∫⁻ b in Ioi (a / d), W b := by
    have hset : {b : ℝ | a < d * max b 0} ∩ Ioi (0 : ℝ) = Ioi (a / d) := by
      ext b
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨hab, hb⟩
        rw [max_eq_left hb.le, mul_comm] at hab
        exact (div_lt_iff₀ hd).mpr hab
      · intro hab
        have hb : 0 < b := lt_trans (div_pos ha hd) hab
        refine ⟨?_, hb⟩
        rw [max_eq_left hb.le, mul_comm]
        exact (div_lt_iff₀ hd).mp hab
    change (∫⁻ b in Ioi (0 : ℝ), {b : ℝ | a < d * max b 0}.indicator W b) = _
    have hmeas : MeasurableSet {b : ℝ | a < d * max b 0} :=
      measurableSet_lt measurable_const
        (measurable_const.mul (measurable_id.max measurable_const))
    rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas, hset]
  have hcoefficient (b : ℝ) (hb : 0 < b) :
      ENNReal.ofReal ((d * max b 0) ^ k / k) ^ (1 / r) =
        ENNReal.ofReal (d ^ k / k) ^ (1 / r) *
          (ENNReal.ofReal b) ^ (k / r) := by
    rw [max_eq_left hb.le, Real.mul_rpow hd.le hb.le, mul_div_right_comm,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
      ← ENNReal.ofReal_rpow_of_nonneg hb.le hk.le, ← ENNReal.rpow_mul]
    congr 2
    ring
  calc
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (a / d), W b) ^ r =
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
          (∫⁻ b in Ioi (0 : ℝ), if a < d * max b 0 then W b else 0) ^ r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      rw [hcut a ha]
    _ ≤ (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((d * max b 0) ^ k / k) ^ (1 / r) * W b) ^ r := hbase
    _ = (ENNReal.ofReal (d ^ k / k) ^ (1 / r) *
        ∫⁻ b in Ioi (0 : ℝ), (ENNReal.ofReal b) ^ (k / r) * W b) ^ r := by
      congr 1
      have hWpow : Measurable (fun b : ℝ => (ENNReal.ofReal b) ^ (k / r) * W b) :=
        (measurable_id.ennreal_ofReal.pow_const _).mul hW
      rw [← lintegral_const_mul _ hWpow]
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      rw [hcoefficient b hb, mul_assoc]
    _ = ENNReal.ofReal (d ^ k / k) *
        (∫⁻ b in Ioi (0 : ℝ), (ENNReal.ofReal b) ^ (k / r) * W b) ^ r := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

/-- Folland's Case I integral estimate with the distribution-function weight.
In the application, `r = q₀ / p₀`, `k = q - q₀`, `u = p₀ - 1`, and `d = C₁`. -/
lemma marcinkiewicz_weighted_tail_minkowski {r k d u : ℝ}
    (hr : 1 ≤ r) (hk : 0 < k) (hd : 0 < d) (hu : 0 ≤ u)
    {D : ℝ → ℝ≥0∞} (hD : Measurable D) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (a / d), (ENNReal.ofReal b) ^ u * D b) ^ r ≤
      ENNReal.ofReal (d ^ k / k) *
        (∫⁻ b in Ioi (0 : ℝ), (ENNReal.ofReal b) ^ (u + k / r) * D b) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  convert marcinkiewicz_tail_minkowski hr hk hd
    (W := fun b => (ENNReal.ofReal b) ^ u * D b)
    ((measurable_id.ennreal_ofReal.pow_const u).mul hD) using 1
  apply congrArg (fun J : ℝ≥0∞ => ENNReal.ofReal (d ^ k / k) * J ^ r)
  apply lintegral_congr
  intro b
  rw [ENNReal.rpow_add_of_nonneg u (k / r) hu (div_nonneg hk.le hr0.le)]
  ac_rfl

/-- The negative-power integral used for the other half of Folland's equation (6.34). -/
lemma marcinkiewicz_lintegral_Ioi_rpow {k c : ℝ} (hk : k < 0) (hc : 0 < c) :
    ∫⁻ a in Ioi c, (ENNReal.ofReal a) ^ (k - 1) =
      ENNReal.ofReal (c ^ k / (-k)) := by
  have hexp : k - 1 < -1 := by linarith
  have hint := integrableOn_Ioi_rpow_of_lt hexp hc
  have hnonneg : ∀ᵐ a ∂(volume.restrict (Ioi c)), 0 ≤ a ^ (k - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact Real.rpow_nonneg (hc.trans ha).le _
  calc
    ∫⁻ a in Ioi c, (ENNReal.ofReal a) ^ (k - 1) =
        ∫⁻ a in Ioi c, ENNReal.ofReal (a ^ (k - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      exact ENNReal.ofReal_rpow_of_pos (hc.trans ha)
    _ = ENNReal.ofReal (c ^ k / (-k)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
        integral_Ioi_rpow_of_lt hexp hc, show k - 1 + 1 = k by ring]
      congr 1
      ring

/-- Folland's Minkowski step and the integral over `c β < α`, with negative power.
Together with `marcinkiewicz_minkowski_Iio` this covers both signs of `σ` in (6.32). -/
lemma marcinkiewicz_minkowski_Ioi {r k : ℝ} (hr : 1 ≤ r) (hk : k < 0)
    {c : ℝ → ℝ} (hc : Measurable c) (hc0 : ∀ b, 0 < b → 0 < c b)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ), if c b < a then W b else 0) ^ r ≤
      (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((c b) ^ k / (-k)) ^ (1 / r) * W b) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let F : ℝ → ℝ → ℝ≥0∞ := fun a b =>
    if c b < a then (ENNReal.ofReal a) ^ ((k - 1) / r) * W b else 0
  have hF : Measurable (Function.uncurry F) := by
    exact Measurable.ite (measurableSet_lt (hc.comp measurable_snd) measurable_fst)
      ((measurable_fst.ennreal_ofReal.pow_const _).mul (hW.comp measurable_snd))
      measurable_const
  have hrow (a : ℝ) :
      ∫⁻ b in Ioi (0 : ℝ), F a b = (ENNReal.ofReal a) ^ ((k - 1) / r) *
        ∫⁻ b in Ioi (0 : ℝ), if c b < a then W b else 0 := by
    rw [← lintegral_const_mul _
      (Measurable.ite (measurableSet_lt hc measurable_const) hW measurable_const)]
    apply lintegral_congr
    intro b
    by_cases hab : c b < a <;> simp [F, hab]
  have hcol (b : ℝ) (hb : 0 < b) :
      ∫⁻ a in Ioi (0 : ℝ), F a b ^ r =
        ENNReal.ofReal ((c b) ^ k / (-k)) * W b ^ r := by
    have hset : Ioi (c b) ∩ Ioi (0 : ℝ) = Ioi (c b) :=
      inter_eq_left.mpr (Ioi_subset_Ioi (hc0 b hb).le)
    calc
      ∫⁻ a in Ioi (0 : ℝ), F a b ^ r =
          ∫⁻ a in Ioi (0 : ℝ), (Ioi (c b)).indicator
            (fun a => (ENNReal.ofReal a) ^ (k - 1) * W b ^ r) a := by
        apply lintegral_congr
        intro a
        by_cases hab : c b < a
        · simp only [F, hab, ite_true, mem_Ioi, indicator_of_mem]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hr0.ne']
        · simp [F, hab, ENNReal.zero_rpow_of_pos hr0]
      _ = ∫⁻ a in Ioi (c b), (ENNReal.ofReal a) ^ (k - 1) * W b ^ r := by
        rw [lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi, hset]
      _ = (∫⁻ a in Ioi (c b), (ENNReal.ofReal a) ^ (k - 1)) * W b ^ r :=
        lintegral_mul_const _ (measurable_id.ennreal_ofReal.pow_const _)
      _ = ENNReal.ofReal ((c b) ^ k / (-k)) * W b ^ r := by
        rw [marcinkiewicz_lintegral_Ioi_rpow hk (hc0 b hb)]
  have hM := lintegral_Lp_lintegral_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ))) hr hF
  have hMpow := ENNReal.rpow_le_rpow hM hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hMpow
  calc
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ), if c b < a then W b else 0) ^ r =
        ∫⁻ a in Ioi (0 : ℝ), (∫⁻ b in Ioi (0 : ℝ), F a b) ^ r := by
      apply lintegral_congr
      intro a
      rw [hrow, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr0.ne']
    _ ≤ (∫⁻ b in Ioi (0 : ℝ), (∫⁻ a in Ioi (0 : ℝ), F a b ^ r) ^ (1 / r)) ^ r :=
      hMpow
    _ = (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((c b) ^ k / (-k)) ^ (1 / r) * W b) ^ r := by
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      rw [hcol b hb, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- Both power-cutoff versions of Folland's Minkowski calculation, in one formula.
The sign of `k = q - qⱼ` determines the integrable half-line in `α`. -/
lemma marcinkiewicz_power_cutoff_minkowski {r k τ u : ℝ} (hr : 1 ≤ r) (hk : k ≠ 0)
    {D : ℝ → ℝ≥0∞} (hD : Measurable D) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ),
          if (if 0 < k then a < b ^ τ else b ^ τ < a) then
            (ENNReal.ofReal b) ^ u * D b else 0) ^ r ≤
      ENNReal.ofReal (1 / |k|) *
        (∫⁻ b in Ioi (0 : ℝ),
          (ENNReal.ofReal b) ^ (u + τ * k / r) * D b) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have habs : 0 < |k| := abs_pos.mpr hk
  let c : ℝ → ℝ := fun b => (max b 0) ^ τ
  let W : ℝ → ℝ≥0∞ := fun b => (ENNReal.ofReal b) ^ u * D b
  have hc : Measurable c := (measurable_id.max measurable_const).pow_const τ
  have hc0 : ∀ b, 0 ≤ c b := fun b => Real.rpow_nonneg (le_max_right b 0) τ
  have hcpos : ∀ b, 0 < b → 0 < c b := by
    intro b hb
    exact Real.rpow_pos_of_pos (lt_max_of_lt_left hb) τ
  have hW : Measurable W := (measurable_id.ennreal_ofReal.pow_const u).mul hD
  have hM :
      ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
          (∫⁻ b in Ioi (0 : ℝ),
            if (if 0 < k then a < c b else c b < a) then W b else 0) ^ r ≤
        (∫⁻ b in Ioi (0 : ℝ),
          ENNReal.ofReal ((c b) ^ k / |k|) ^ (1 / r) * W b) ^ r := by
    by_cases hkpos : 0 < k
    · simpa only [hkpos, ite_true, abs_of_pos hkpos] using
        marcinkiewicz_minkowski_Iio hr hkpos hc hc0 hW
    · have hkneg : k < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hk
      simpa only [hkpos, ite_false, abs_of_neg hkneg] using
        marcinkiewicz_minkowski_Ioi hr hkneg hc hcpos hW
  have hcoefficient (b : ℝ) (hb : 0 < b) :
      ENNReal.ofReal ((c b) ^ k / |k|) ^ (1 / r) * W b =
        ENNReal.ofReal (1 / |k|) ^ (1 / r) *
          ((ENNReal.ofReal b) ^ (u + τ * k / r) * D b) := by
    have hsplit : ENNReal.ofReal ((c b) ^ k / |k|) =
        ENNReal.ofReal (1 / |k|) * (ENNReal.ofReal b) ^ (τ * k) := by
      dsimp only [c]
      rw [max_eq_left hb.le, ← Real.rpow_mul hb.le, div_eq_mul_inv,
        ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _),
        ← ENNReal.ofReal_rpow_of_pos hb, one_div, mul_comm]
    rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)]
    change (_ * ((ENNReal.ofReal b) ^ (τ * k)) ^ (1 / r)) *
      ((ENNReal.ofReal b) ^ u * D b) = _
    rw [← ENNReal.rpow_mul]
    have hexp : τ * k * (1 / r) + u = u + τ * k / r := by ring
    rw [← hexp, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top]
    ac_rfl
  calc
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
        (∫⁻ b in Ioi (0 : ℝ),
          if (if 0 < k then a < b ^ τ else b ^ τ < a) then
            (ENNReal.ofReal b) ^ u * D b else 0) ^ r =
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) *
          (∫⁻ b in Ioi (0 : ℝ),
            if (if 0 < k then a < c b else c b < a) then W b else 0) ^ r := by
      apply lintegral_congr
      intro a
      apply congrArg (fun J : ℝ≥0∞ => (ENNReal.ofReal a) ^ (k - 1) * J ^ r)
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      change 0 < b at hb
      simp only [c, W, max_eq_left hb.le]
    _ ≤ (∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((c b) ^ k / |k|) ^ (1 / r) * W b) ^ r := hM
    _ = (ENNReal.ofReal (1 / |k|) ^ (1 / r) *
        ∫⁻ b in Ioi (0 : ℝ),
          (ENNReal.ofReal b) ^ (u + τ * k / r) * D b) ^ r := by
      congr 1
      have hm : Measurable
          (fun b : ℝ => (ENNReal.ofReal b) ^ (u + τ * k / r) * D b) :=
        (measurable_id.ennreal_ofReal.pow_const _).mul hD
      rw [← lintegral_const_mul _ hm]
      exact setLIntegral_congr_fun measurableSet_Ioi hcoefficient
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

/-- Convert the power-cutoff Minkowski estimate into a moment bound using layer cake.
The premise `hN` is supplied by one of the two truncation identities (6.29). -/
lemma marcinkiewiczFull_moment_of_power_cutoff {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {s v p k τ : ℝ}
    (hs : 1 ≤ s) (hsv : s ≤ v) (hp : 0 < p) (hk : k ≠ 0)
    (hexp : s - 1 + τ * k / (v / s) = p - 1)
    {N : ℝ → ℝ≥0∞}
    (hN : ∀ a, 0 < a → N a ^ s ≤ ENNReal.ofReal s *
      ∫⁻ b in Ioi (0 : ℝ),
        if (if 0 < k then a < b ^ τ else b ^ τ < a) then
          (ENNReal.ofReal b) ^ (s - 1) * μ {x | b < ‖f x‖} else 0) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * N a ^ v ≤
      ENNReal.ofReal ((s / p) ^ (v / s) / |k|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (v / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hv0 : 0 < v := hs0.trans_le hsv
  have hr : 1 ≤ v / s := (one_le_div hs0).mpr hsv
  have hr0 : 0 < v / s := div_pos hv0 hs0
  have habs : 0 < |k| := abs_pos.mpr hk
  have hsr : s * (v / s) = v := by field_simp
  let D : ℝ → ℝ≥0∞ := fun b => μ {x | b < ‖f x‖}
  have hD : Measurable D := Antitone.measurable
    (fun _ _ hab => measure_mono (fun _ hx => lt_of_le_of_lt hab hx))
  let J : ℝ≥0∞ := ∫⁻ b in Ioi (0 : ℝ), (ENNReal.ofReal b) ^ (p - 1) * D b
  let K : ℝ → ℝ≥0∞ := fun a => ∫⁻ b in Ioi (0 : ℝ),
    if (if 0 < k then a < b ^ τ else b ^ τ < a) then
      (ENNReal.ofReal b) ^ (s - 1) * D b else 0
  have hJ : J = (ENNReal.ofReal p)⁻¹ * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [lp_norm_distribution_function hp hf, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      one_mul]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
    rw [ENNReal.ofReal_rpow_of_pos hb, mul_comm]
  have hpoint (a : ℝ) (ha : 0 < a) :
      N a ^ v ≤ (ENNReal.ofReal s) ^ (v / s) * K a ^ (v / s) := by
    have h := ENNReal.rpow_le_rpow (hN a ha) hr0.le
    rwa [← ENNReal.rpow_mul, hsr, ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at h
  have hconst :
      (ENNReal.ofReal s) ^ (v / s) * ENNReal.ofReal (1 / |k|) *
          ((ENNReal.ofReal p)⁻¹) ^ (v / s) =
        ENNReal.ofReal ((s / p) ^ (v / s) / |k|) := by
    rw [ENNReal.ofReal_rpow_of_pos hs0, ← ENNReal.ofReal_inv_of_pos hp,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hp),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hs0.le hp.le, Real.inv_rpow hp.le]
    ring
  calc
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * N a ^ v ≤
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal s) ^ (v / s) *
          ((ENNReal.ofReal a) ^ (k - 1) * K a ^ (v / s)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      calc
        _ ≤ (ENNReal.ofReal a) ^ (k - 1) *
            ((ENNReal.ofReal s) ^ (v / s) * K a ^ (v / s)) :=
          mul_le_mul_right (hpoint a ha) _
        _ = _ := by ac_rfl
    _ = (ENNReal.ofReal s) ^ (v / s) *
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * K a ^ (v / s) :=
      lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
    _ ≤ (ENNReal.ofReal s) ^ (v / s) * (ENNReal.ofReal (1 / |k|) * J ^ (v / s)) := by
      apply mul_le_mul_right
      simpa only [hexp] using
        marcinkiewicz_power_cutoff_minkowski (τ := τ) (u := s - 1) hr hk hD
    _ = ENNReal.ofReal ((s / p) ^ (v / s) / |k|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (v / s)) := by
      rw [hJ, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul]
      calc
        _ = ((ENNReal.ofReal s) ^ (v / s) * ENNReal.ofReal (1 / |k|) *
            ((ENNReal.ofReal p)⁻¹) ^ (v / s)) *
              eLpNorm f (ENNReal.ofReal p) μ ^ (p * (v / s)) := by ac_rfl
        _ = _ := by rw [hconst]

/-- The upper-truncation moment in the finite-output case of Folland's proof.
The sign and exponent assumptions are the two consequences of equation (6.32). -/
lemma marcinkiewiczFull_gA_moment_bound_sigma {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p₀ q₀ p q σ : ℝ}
    (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀) (hp : 0 < p)
    (hk : q - q₀ ≠ 0) (hσ : σ ≠ 0) (hsign : 0 < q - q₀ ↔ 0 < σ)
    (hexp : p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₀ - 1) *
        eLpNorm (marcinkiewiczFull_gA (a ^ σ) f) (ENNReal.ofReal p₀) μ ^ q₀ ≤
      ENNReal.ofReal ((p₀ / p) ^ (q₀ / p₀) / |q - q₀|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (q₀ / p₀)) := by
  apply marcinkiewiczFull_moment_of_power_cutoff hf hp₀ hpq₀ hp hk hexp
  intro a ha
  have hA : 0 < a ^ σ := Real.rpow_pos_of_pos ha σ
  refine (eLpNorm_marcinkiewiczFull_gA_rpow_le hf hA.le hp₀).trans_eq ?_
  apply congrArg (fun J : ℝ≥0∞ => ENNReal.ofReal p₀ * J)
  have hset : Ioi (a ^ σ) ∩ Ioi (0 : ℝ) = Ioi (a ^ σ) :=
    inter_eq_left.mpr (Ioi_subset_Ioi hA.le)
  calc
    ∫⁻ b in Ioi (a ^ σ), μ {x | b < ‖f x‖} * ENNReal.ofReal (b ^ (p₀ - 1)) =
        ∫⁻ b in Ioi (0 : ℝ), (Ioi (a ^ σ)).indicator
          (fun b => (ENNReal.ofReal b) ^ (p₀ - 1) * μ {x | b < ‖f x‖}) b := by
      rw [lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hset]
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      rw [ENNReal.ofReal_rpow_of_pos (hA.trans hb), mul_comm]
    _ = ∫⁻ b in Ioi (0 : ℝ),
        if (if 0 < q - q₀ then a < b ^ (1 / σ) else b ^ (1 / σ) < a) then
          (ENNReal.ofReal b) ^ (p₀ - 1) * μ {x | b < ‖f x‖} else 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      change 0 < b at hb
      simp only [indicator_apply, mem_Ioi]
      by_cases hkpos : 0 < q - q₀
      · have hiff : a ^ σ < b ↔ a < b ^ (1 / σ) := by
          simpa only [one_div] using
            (Real.lt_rpow_inv_iff_of_pos ha.le hb.le (hsign.mp hkpos)).symm
        simp only [hkpos, ite_true, hiff]
      · have hσneg : σ < 0 :=
          lt_of_le_of_ne (le_of_not_gt (fun h => hkpos (hsign.mpr h))) hσ
        have hiff : a ^ σ < b ↔ b ^ (1 / σ) < a := by
          simpa only [one_div] using (Real.rpow_inv_lt_iff_of_neg hb ha hσneg).symm
        simp only [hkpos, ite_false, hiff]

/-- The lower-truncation moment in the finite-output case of Folland's proof.
The exponent `q - q₁` has the opposite sign to the truncation exponent `σ`. -/
lemma marcinkiewiczFull_hA_moment_bound_sigma {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p₁ q₁ p q σ : ℝ}
    (hp₁ : 1 ≤ p₁) (hpq₁ : p₁ ≤ q₁) (hp : 0 < p)
    (hk : q - q₁ ≠ 0) (hσ : σ ≠ 0) (hsign : 0 < q - q₁ ↔ σ < 0)
    (hexp : p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₁ - 1) *
        eLpNorm (marcinkiewiczFull_hA (a ^ σ) f) (ENNReal.ofReal p₁) μ ^ q₁ ≤
      ENNReal.ofReal ((p₁ / p) ^ (q₁ / p₁) / |q - q₁|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (q₁ / p₁)) := by
  apply marcinkiewiczFull_moment_of_power_cutoff hf hp₁ hpq₁ hp hk hexp
  intro a ha
  have hA : 0 < a ^ σ := Real.rpow_pos_of_pos ha σ
  refine (eLpNorm_marcinkiewiczFull_hA_rpow_eq hf hA.le
    (zero_lt_one.trans_le hp₁)).le.trans_eq ?_
  apply congrArg (fun J : ℝ≥0∞ => ENNReal.ofReal p₁ * J)
  have hset : Iio (a ^ σ) ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) (a ^ σ) := by
    ext b
    simp [and_comm]
  calc
    ∫⁻ b in Ioo (0 : ℝ) (a ^ σ),
        μ {x | b < ‖f x‖} * ENNReal.ofReal (b ^ (p₁ - 1)) =
        ∫⁻ b in Ioi (0 : ℝ), (Iio (a ^ σ)).indicator
          (fun b => (ENNReal.ofReal b) ^ (p₁ - 1) * μ {x | b < ‖f x‖}) b := by
      rw [lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hset]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
      rw [ENNReal.ofReal_rpow_of_pos hb.1, mul_comm]
    _ = ∫⁻ b in Ioi (0 : ℝ),
        if (if 0 < q - q₁ then a < b ^ (1 / σ) else b ^ (1 / σ) < a) then
          (ENNReal.ofReal b) ^ (p₁ - 1) * μ {x | b < ‖f x‖} else 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      change 0 < b at hb
      simp only [indicator_apply, mem_Iio]
      by_cases hkpos : 0 < q - q₁
      · have hiff : b < a ^ σ ↔ a < b ^ (1 / σ) := by
          simpa only [one_div] using (Real.lt_rpow_inv_iff_of_neg ha hb (hsign.mp hkpos)).symm
        simp only [hkpos, ite_true, hiff]
      · have hσpos : 0 < σ :=
          lt_of_le_of_ne (le_of_not_gt (fun h => hkpos (hsign.mpr h))) hσ.symm
        have hiff : b < a ^ σ ↔ b ^ (1 / σ) < a := by
          simpa only [one_div] using
            (Real.rpow_inv_lt_iff_of_pos hb.le ha.le hσpos).symm
        simp only [hkpos, ite_false, hiff]

/-- Two weak distribution bounds give an integrable layer-cake moment by splitting at one.
This is the direct argument for the equal-input-exponent case (Folland, Exercise 42). -/
lemma marcinkiewicz_lintegral_two_weak_bounds {q₀ q q₁ : ℝ}
    (hq₀ : q₀ < q) (hq₁ : q < q₁) {D : ℝ → ℝ≥0∞} {K₀ K₁ : ℝ≥0∞}
    (h₀ : ∀ a, 0 < a → D a ≤ K₀ * (ENNReal.ofReal a) ^ (-q₀))
    (h₁ : ∀ a, 0 < a → D a ≤ K₁ * (ENNReal.ofReal a) ^ (-q₁)) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - 1) * D a ≤
      K₀ * ENNReal.ofReal (1 / (q - q₀)) +
        K₁ * ENNReal.ofReal (1 / (q₁ - q)) := by
  have hpoint {w : ℝ} {K : ℝ≥0∞}
      (h : ∀ a, 0 < a → D a ≤ K * (ENNReal.ofReal a) ^ (-w))
      (a : ℝ) (ha : 0 < a) :
      (ENNReal.ofReal a) ^ (q - 1) * D a ≤ K * (ENNReal.ofReal a) ^ (q - w - 1) := by
    calc
      _ ≤ (ENNReal.ofReal a) ^ (q - 1) * (K * (ENNReal.ofReal a) ^ (-w)) :=
        mul_le_mul_right (h a ha) _
      _ = _ := by
        rw [show q - w - 1 = (q - 1) + (-w) by ring,
          ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
        ac_rfl
  have hlow :
      ∫⁻ a in Ioc (0 : ℝ) 1, (ENNReal.ofReal a) ^ (q - 1) * D a ≤
        K₀ * ENNReal.ofReal (1 / (q - q₀)) := by
    calc
      _ ≤ ∫⁻ a in Ioc (0 : ℝ) 1, K₀ * (ENNReal.ofReal a) ^ (q - q₀ - 1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        exact hpoint h₀ a ha.1
      _ = _ := by
        have hm : Measurable (fun a : ℝ => (ENNReal.ofReal a) ^ (q - q₀ - 1)) :=
          measurable_id.ennreal_ofReal.pow_const _
        rw [lintegral_const_mul _ hm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          marcinkiewicz_lintegral_Ioo_rpow (sub_pos.mpr hq₀) zero_le_one,
          Real.one_rpow]
  have hhigh :
      ∫⁻ a in Ioi (1 : ℝ), (ENNReal.ofReal a) ^ (q - 1) * D a ≤
        K₁ * ENNReal.ofReal (1 / (q₁ - q)) := by
    calc
      _ ≤ ∫⁻ a in Ioi (1 : ℝ), K₁ * (ENNReal.ofReal a) ^ (q - q₁ - 1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        exact hpoint h₁ a (zero_lt_one.trans ha)
      _ = _ := by
        have hm : Measurable (fun a : ℝ => (ENNReal.ofReal a) ^ (q - q₁ - 1)) :=
          measurable_id.ennreal_ofReal.pow_const _
        rw [lintegral_const_mul _ hm,
          marcinkiewicz_lintegral_Ioi_rpow (sub_neg.mpr hq₁) zero_lt_one,
          Real.one_rpow, neg_sub]
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
    exact disjoint_left.mpr fun a ha hb => (not_lt_of_ge ha.2) hb
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioi hd]
  exact add_le_add hlow hhigh

/-- The upper-truncation moment with Folland's scaled cutoff `A = (α / d)^σ`. -/
lemma marcinkiewiczFull_gA_moment_bound_scaled_sigma {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p₀ q₀ p q σ d : ℝ}
    (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀) (hp : 0 < p) (hd : 0 < d)
    (hk : q - q₀ ≠ 0) (hσ : σ ≠ 0) (hsign : 0 < q - q₀ ↔ 0 < σ)
    (hexp : p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₀ - 1) *
        eLpNorm (marcinkiewiczFull_gA ((a / d) ^ σ) f) (ENNReal.ofReal p₀) μ ^ q₀ ≤
      ENNReal.ofReal ((p₀ / p) ^ (q₀ / p₀) * d ^ (q - q₀) / |q - q₀|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (q₀ / p₀)) := by
  rw [marcinkiewiczFull_weighted_dilation
    (fun a => eLpNorm (marcinkiewiczFull_gA (a ^ σ) f) (ENNReal.ofReal p₀) μ ^ q₀)
    (q - q₀) hd]
  refine (mul_le_mul_right
    (marcinkiewiczFull_gA_moment_bound_sigma hf hp₀ hpq₀ hp hk hσ hsign hexp)
    (ENNReal.ofReal (d ^ (q - q₀)))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  congr 2
  ring

/-- The lower-truncation moment with Folland's scaled cutoff `A = (α / d)^σ`. -/
lemma marcinkiewiczFull_hA_moment_bound_scaled_sigma {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p₁ q₁ p q σ d : ℝ}
    (hp₁ : 1 ≤ p₁) (hpq₁ : p₁ ≤ q₁) (hp : 0 < p) (hd : 0 < d)
    (hk : q - q₁ ≠ 0) (hσ : σ ≠ 0) (hsign : 0 < q - q₁ ↔ σ < 0)
    (hexp : p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₁ - 1) *
        eLpNorm (marcinkiewiczFull_hA ((a / d) ^ σ) f) (ENNReal.ofReal p₁) μ ^ q₁ ≤
      ENNReal.ofReal ((p₁ / p) ^ (q₁ / p₁) * d ^ (q - q₁) / |q - q₁|) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (p * (q₁ / p₁)) := by
  rw [marcinkiewiczFull_weighted_dilation
    (fun a => eLpNorm (marcinkiewiczFull_hA (a ^ σ) f) (ENNReal.ofReal p₁) μ ^ q₁)
    (q - q₁) hd]
  refine (mul_le_mul_right
    (marcinkiewiczFull_hA_moment_bound_sigma hf hp₁ hpq₁ hp hk hσ hsign hexp)
    (ENNReal.ofReal (d ^ (q - q₁)))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  congr 2
  ring

/-- The moment estimate for the upper truncation in Folland's Case I.
It uses precisely the clipped upper part and therefore retains the factor `(p₀ / p)ʳ`. -/
lemma marcinkiewiczFull_gA_moment_bound {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p₀ p q₀ q d : ℝ}
    (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀) (hp : p₀ < p) (hq : q₀ < q)
    (hscale : p * q₀ / p₀ = q) (hd : 0 < d) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (q - q₀ - 1) *
        eLpNorm (marcinkiewiczFull_gA (a / d) f) (ENNReal.ofReal p₀) μ ^ q₀ ≤
      ENNReal.ofReal ((p₀ / p) ^ (q₀ / p₀) * d ^ (q - q₀) / (q - q₀)) *
        eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hq₀0 : 0 < q₀ := hp₀0.trans_le hpq₀
  have hk : 0 < q - q₀ := sub_pos.mpr hq
  have hpr : p * (q₀ / p₀) = q := by simpa only [mul_div_assoc] using hscale
  have hexp : p₀ - 1 + (1 / (1 : ℝ)) * (q - q₀) / (q₀ / p₀) = p - 1 := by
    have heq : p * q₀ = q * p₀ := (div_eq_iff hp₀0.ne').mp hscale
    field_simp
    nlinarith
  have h := marcinkiewiczFull_gA_moment_bound_scaled_sigma (σ := 1) hf
    hp₀ hpq₀ (hp₀0.trans hp) hd hk.ne' one_ne_zero (iff_of_true hk zero_lt_one) hexp
  simpa only [Real.rpow_one, abs_of_pos hk, hpr] using h

/-- Folland's Case II for a normalized input, after choosing the cutoff that removes
the infinite-output distribution term. The cutoff premise is the sharp (6.29) estimate. -/
lemma marcinkiewiczFull_caseII_unit_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p q₀ q σ d : ℝ} (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : q₀ < q) (hσ : 0 < σ) (hd : 0 < d)
    (hexp : p₀ - 1 + (1 / σ) * (q - q₀) / (q₀ / p₀) = p - 1)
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
      eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm f (ENNReal.ofReal p) μ = 1)
    (hcut : ∀ a, 0 < a → (C₁ : ℝ≥0∞) *
      eLpNorm (marcinkiewiczFull_hA ((a / d) ^ σ) f) (ENNReal.ofReal p₁) μ ≤
        ENNReal.ofReal a) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧ eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) *
        d ^ (q - q₀) / (q - q₀)) ^ (1 / q)) := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp0 : 0 < p := hp₀0.trans hp₀p
  have hq₀0 : 0 < q₀ := hp₀0.trans_le hpq₀
  have hq0 : 0 < q := hq₀0.trans hq
  have hk : 0 < q - q₀ := sub_pos.mpr hq
  have hTf := (marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁
    zero_lt_one hT_meas hT_add hf).1
  have hlevel (a : ℝ) (ha : 0 < a) : ν {y | 2 * a < ‖T f y‖} ≤
      ((C₀ : ℝ≥0∞) *
        eLpNorm (marcinkiewiczFull_gA ((a / d) ^ σ) f) (ENNReal.ofReal p₀) μ /
          ENNReal.ofReal a) ^ q₀ := by
    have hA : 0 < (a / d) ^ σ := Real.rpow_pos_of_pos (div_pos ha hd) σ
    have hdec := marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁ hA
      hT_meas hT_add hf
    exact marcinkiewiczFull_distribution_top_split_le hdec.2.2.1 hdec.2.2.2 hq₀0
      (hT₀ (memLp_marcinkiewiczFull_gA hA hp₀0 hp₀p hf)) ha
      ((hT₁ (memLp_marcinkiewiczFull_hA hA hp0 hpp₁ hf)).trans (hcut a ha))
  have hm := marcinkiewiczFull_gA_moment_bound_scaled_sigma hf.aestronglyMeasurable
    hp₀ hpq₀ hp0 hd hk.ne' hσ.ne' (iff_of_true hk hσ) hexp
  simp only [hnorm, ENNReal.one_rpow, mul_one, abs_of_pos hk] at hm
  have hb := marcinkiewiczFull_norm_rpow_le_of_distribution hTf hq₀0 hq0 hlevel hm
  have ha : 0 ≤ (p₀ / p) ^ (q₀ / p₀) * d ^ (q - q₀) / (q - q₀) := by positivity
  have hroot := marcinkiewiczFull_root_two_coefficients hq₀0 zero_lt_one hq0 ha
    (show (0 : ℝ) ≤ 0 by rfl) (C₀ := C₀) (C₁ := 0) (by
      simpa only [ENNReal.ofReal_zero, mul_zero, add_zero, mul_assoc] using hb)
  have hbound : eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) *
        d ^ (q - q₀) / (q - q₀)) ^ (1 / q)) := by
    convert hroot using 1 <;> congr 3 <;>
      simp only [NNReal.coe_zero, mul_zero, add_zero] <;> ring
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

/-- Folland's Case III for a normalized input, with the upper distribution term removed. -/
lemma marcinkiewiczFull_caseIII_unit_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p q₁ q σ d : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₁ : p₁ ≤ q₁)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : q₁ < q) (hσ : σ < 0) (hd : 0 < d)
    (hexp : p₁ - 1 + (1 / σ) * (q - q₁) / (q₁ / p₁) = p - 1)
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
      eLpNorm (T g) ∞ ν ≤ C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm f (ENNReal.ofReal p) μ = 1)
    (hcut : ∀ a, 0 < a → (C₀ : ℝ≥0∞) *
      eLpNorm (marcinkiewiczFull_gA ((a / d) ^ σ) f) (ENNReal.ofReal p₀) μ ≤
        ENNReal.ofReal a) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧ eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) *
        d ^ (q - q₁) / (q - q₁)) ^ (1 / q)) := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp0 : 0 < p := hp₀0.trans hp₀p
  have hq₁0 : 0 < q₁ := zero_lt_one.trans_le (hp₁.trans hpq₁)
  have hq0 : 0 < q := hq₁0.trans hq
  have hk : 0 < q - q₁ := sub_pos.mpr hq
  have hTf := (marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁
    zero_lt_one hT_meas hT_add hf).1
  have hlevel (a : ℝ) (ha : 0 < a) : ν {y | 2 * a < ‖T f y‖} ≤
      ((C₁ : ℝ≥0∞) *
        eLpNorm (marcinkiewiczFull_hA ((a / d) ^ σ) f) (ENNReal.ofReal p₁) μ /
          ENNReal.ofReal a) ^ q₁ := by
    have hA : 0 < (a / d) ^ σ := Real.rpow_pos_of_pos (div_pos ha hd) σ
    have hdec := marcinkiewiczFull_finite_decomposition hp₀0 hp₀p hpp₁ hA
      hT_meas hT_add hf
    have hsub : ∀ᵐ y ∂ν, ‖T f y‖ ≤
        ‖T (marcinkiewiczFull_hA ((a / d) ^ σ) f) y‖ +
          ‖T (marcinkiewiczFull_gA ((a / d) ^ σ) f) y‖ := by
      simpa only [add_comm] using hdec.2.2.2
    exact marcinkiewiczFull_distribution_top_split_le hdec.2.1 hsub hq₁0
      (hT₁ (memLp_marcinkiewiczFull_hA hA hp0 hpp₁ hf)) ha
      ((hT₀ (memLp_marcinkiewiczFull_gA hA hp₀0 hp₀p hf)).trans (hcut a ha))
  have hm := marcinkiewiczFull_hA_moment_bound_scaled_sigma hf.aestronglyMeasurable
    hp₁ hpq₁ hp0 hd hk.ne' hσ.ne (iff_of_true hk hσ) hexp
  simp only [hnorm, ENNReal.one_rpow, mul_one, abs_of_pos hk] at hm
  have hb := marcinkiewiczFull_norm_rpow_le_of_distribution hTf hq₁0 hq0 hlevel hm
  have ha : 0 ≤ (p₁ / p) ^ (q₁ / p₁) * d ^ (q - q₁) / (q - q₁) := by positivity
  have hroot := marcinkiewiczFull_root_two_coefficients hq₁0 zero_lt_one hq0 ha
    (show (0 : ℝ) ≤ 0 by rfl) (C₀ := C₁) (C₁ := 0) (by
      simpa only [ENNReal.ofReal_zero, mul_zero, add_zero, mul_assoc] using hb)
  have hbound : eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) *
        d ^ (q - q₁) / (q - q₁)) ^ (1 / q)) := by
    convert hroot using 1 <;> congr 3 <;>
      simp only [NNReal.coe_zero, mul_zero, add_zero] <;> ring
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

/-- Folland's Case II with its actual threshold and constant, extended by homogeneity. -/
lemma marcinkiewiczFull_caseII_real_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p q₀ q : ℝ} (hp₀ : 1 ≤ p₀) (hpq₀ : p₀ ≤ q₀)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : q₀ < q)
    (hexp : p₀ - 1 + (1 / (p₁ / (p₁ - p))) * (q - q₀) / (q₀ / p₀) = p - 1)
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
  have hp0 : 0 < p := hp₀0.trans hp₀p
  have hp₁0 : 0 < p₁ := hp0.trans hpp₁
  have hq₀0 : 0 < q₀ := hp₀0.trans_le hpq₀
  have hq0 : 0 < q := hq₀0.trans hq
  have hC₁0 : 0 < (C₁ : ℝ) := by exact_mod_cast hC₁
  let d : ℝ := (C₁ : ℝ) * (p₁ / p) ^ (1 / p₁)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdpow : d ^ p₁ = (C₁ : ℝ) ^ p₁ * (p₁ / p) := by
    dsimp only [d]
    rw [Real.mul_rpow C₁.coe_nonneg (Real.rpow_nonneg (div_pos hp₁0 hp0).le _),
      ← Real.rpow_mul (div_pos hp₁0 hp0).le, one_div_mul_cancel hp₁0.ne', Real.rpow_one]
  have hdexp : d ^ (q - q₀) =
      (C₁ : ℝ) ^ (q - q₀) * (p₁ / p) ^ ((q - q₀) / p₁) := by
    dsimp only [d]
    rw [Real.mul_rpow C₁.coe_nonneg (Real.rpow_nonneg (div_pos hp₁0 hp0).le _),
      ← Real.rpow_mul (div_pos hp₁0 hp0).le]
    congr 2
    ring
  let B : ℝ≥0 := NNReal.mk (2 * (q * (C₀ : ℝ) ^ q₀ * (C₁ : ℝ) ^ (q - q₀) *
    (p₀ / p) ^ (q₀ / p₀) * (p₁ / p) ^ ((q - q₀) / p₁) / (q - q₀)) ^
      (1 / q)) (by positivity)
  have hcoefficient : 2 * (q * (C₀ : ℝ) ^ q₀ * (p₀ / p) ^ (q₀ / p₀) *
      d ^ (q - q₀) / (q - q₀)) ^ (1 / q) = (B : ℝ) := by
    simp only [B, NNReal.coe_mk]
    rw [hdexp]
    congr 2
    ring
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
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mpr
        (marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero hq₀0 hweak))
    (fun {g} hg hgnorm => by
      have hunit := marcinkiewiczFull_caseII_unit_bound hp₀ hpq₀ hp₀p hpp₁ hq
        (div_pos hp₁0 (sub_pos.mpr hpp₁)) hd hexp hT_meas hT_add hT₀ hT₁ hg hgnorm
        (fun a ha => by
          simpa only [ENNReal.ofReal_coe_nnreal] using
            marcinkiewiczFull_hA_threshold_bound hg.aestronglyMeasurable hp0 hpp₁
              C₁.coe_nonneg hd ha hdpow hgnorm)
      rw [ENNReal.coe_nnreal_eq]
      simpa only [hcoefficient] using hunit.2) hf
  rw [ENNReal.coe_nnreal_eq B] at hresult
  simpa only [B, NNReal.coe_mk] using hresult

/-- Folland's Case III with its actual threshold and constant, extended by homogeneity. -/
lemma marcinkiewiczFull_caseIII_real_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p q₁ q : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₁ : p₁ ≤ q₁)
    (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hq : q₁ < q)
    (hexp : p₁ - 1 + (1 / (p₀ / (p₀ - p))) * (q - q₁) / (q₁ / p₁) = p - 1)
    {C₀ C₁ : ℝ≥0} (hC₀ : 0 < C₀) {T : (X → 𝕜) → Y → 𝕜}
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
      eLpNorm (T g) ∞ ν ≤ C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g (ENNReal.ofReal p₁) μ →
      (⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁)) ≤
        C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (T f) (ENNReal.ofReal q) ν ∧ eLpNorm (T f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (2 * (q * (C₁ : ℝ) ^ q₁ * (C₀ : ℝ) ^ (q - q₁) *
        (p₁ / p) ^ (q₁ / p₁) * (p₀ / p) ^ ((q - q₁) / p₀) /
          (q - q₁)) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp0 : 0 < p := hp₀0.trans hp₀p
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hq₁0 : 0 < q₁ := hp₁0.trans_le hpq₁
  have hq0 : 0 < q := hq₁0.trans hq
  have hC₀0 : 0 < (C₀ : ℝ) := by exact_mod_cast hC₀
  let d : ℝ := (C₀ : ℝ) * (p₀ / p) ^ (1 / p₀)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdpow : d ^ p₀ = (C₀ : ℝ) ^ p₀ * (p₀ / p) := by
    dsimp only [d]
    rw [Real.mul_rpow C₀.coe_nonneg (Real.rpow_nonneg (div_pos hp₀0 hp0).le _),
      ← Real.rpow_mul (div_pos hp₀0 hp0).le, one_div_mul_cancel hp₀0.ne', Real.rpow_one]
  have hdexp : d ^ (q - q₁) =
      (C₀ : ℝ) ^ (q - q₁) * (p₀ / p) ^ ((q - q₁) / p₀) := by
    dsimp only [d]
    rw [Real.mul_rpow C₀.coe_nonneg (Real.rpow_nonneg (div_pos hp₀0 hp0).le _),
      ← Real.rpow_mul (div_pos hp₀0 hp0).le]
    congr 2
    ring
  let B : ℝ≥0 := NNReal.mk (2 * (q * (C₁ : ℝ) ^ q₁ * (C₀ : ℝ) ^ (q - q₁) *
    (p₁ / p) ^ (q₁ / p₁) * (p₀ / p) ^ ((q - q₁) / p₀) / (q - q₁)) ^
      (1 / q)) (by positivity)
  have hcoefficient : 2 * (q * (C₁ : ℝ) ^ q₁ * (p₁ / p) ^ (q₁ / p₁) *
      d ^ (q - q₁) / (q - q₁)) ^ (1 / q) = (B : ℝ) := by
    simp only [B, NNReal.coe_mk]
    rw [hdexp]
    congr 2
    ring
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
      have hg₁zero : eLpNorm g (ENNReal.ofReal p₁) μ = 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp₁0).ne').mpr hgzero
      have hg₁ : MemLp g (ENNReal.ofReal p₁) μ := by
        rw [memLp_iff, hg₁zero]
        exact ENNReal.zero_lt_top
      have hweak := hT₁ hg₁
      rw [hg₁zero, mul_zero] at hweak
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mpr
        (marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero hq₁0 hweak))
    (fun {g} hg hgnorm => by
      have hunit := marcinkiewiczFull_caseIII_unit_bound hp₀ hp₁ hpq₁ hp₀p hpp₁ hq
        (div_neg_of_pos_of_neg hp₀0 (sub_neg.mpr hp₀p)) hd hexp
        hT_meas hT_add hT₀ hT₁ hg hgnorm (fun a ha => by
          simpa only [ENNReal.ofReal_coe_nnreal] using
            marcinkiewiczFull_gA_threshold_bound hg.aestronglyMeasurable hp₀ hp₀p
              C₀.coe_nonneg hd ha hdpow hgnorm)
      rw [ENNReal.coe_nnreal_eq]
      simpa only [hcoefficient] using hunit.2) hf
  rw [ENNReal.coe_nnreal_eq B] at hresult
  simpa only [B, NNReal.coe_mk] using hresult

end AnalysisBase.Lp
