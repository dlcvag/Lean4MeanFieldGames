/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Potential estimate on balls for $C^1$ functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
§4.5.2, Lemma 4.1 (p. 164).

* `AnalysisBase.Sobolev.ball_potential_estimate_c1`: for each `1 ≤ p < ∞`, there exists a constant
  `C > 0` depending only on `n` and `p` such that for every closed ball `B(x, r) ⊂ ℝ^n` (`r > 0`),
  every `z ∈ B(x, r)`, and every `f` of class `C^1` on `B(x, r)`,
  `∫ y in B(x, r), |f y - f z| ^ p ≤`
  `C * r ^ (n + p - 1) * ∫ y in B(x, r), ‖Df y‖ ^ p * ‖y - z‖ ^ (1 - n)`.

Compare `AnalysisBase.Sobolev.ball_average_potential_estimate_c1` in
`lean/AnalysisBase/Sobolev/MorreyC1.lean`, which covers only `p = 1` and `z = x` (center of the
open ball). Here both general `1 ≤ p < ∞` and arbitrary basepoints `z ∈ B(x, r)` are proved, as
needed for Poincaré's inequality on balls (Theorem 4.9). Both Bochner integrals are shown to be
integrable on `B(x, r)` so the inequality is non-vacuous.
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem lintegral_Ioc_zero_one_rpow_le {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ t in Ioc (0 : ℝ) 1, g t ∂volume) ^ p ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g t ^ p ∂volume := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      have hsub : p - 1 ≠ 0 := by linarith
      dsimp [q]
      field_simp
      ring
    set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have hν1 : ν univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hg.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have hone : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ^ q ∂ν) ^ (1 / q) = 1 := by
      simp [hν1]
    have hle1 : ∫⁻ t : ℝ, g t ∂ν ≤ (∫⁻ t : ℝ, g t ^ p ∂ν) ^ (1 / p) := by
      calc ∫⁻ t : ℝ, g t ∂ν = ∫⁻ t : ℝ, g t * 1 ∂ν := by simp
        _ ≤ (∫⁻ t : ℝ, g t ^ p ∂ν) ^ (1 / p) * (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ^ q ∂ν) ^ (1 / q) := hhold
        _ = (∫⁻ t : ℝ, g t ^ p ∂ν) ^ (1 / p) := by rw [hone, mul_one]
    calc (∫⁻ t : ℝ, g t ∂ν) ^ p
        ≤ ((∫⁻ t : ℝ, g t ^ p ∂ν) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hle1 hp0.le
      _ = ∫⁻ t : ℝ, g t ^ p ∂ν := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

private theorem segment_rpow_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {x z y : E n} {r : ℝ}
    {f : E n → ℝ} (hf : ∀ w ∈ closedBall x r, ContDiffAt ℝ 1 f w)
    (hz : z ∈ closedBall x r) (hy : y ∈ closedBall x r) :
    ‖f y - f z‖ₑ ^ p ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (z + t • (y - z))‖ₑ ^ p * ‖y - z‖ₑ ^ p ∂volume := by
  have hp0 : 0 ≤ p := by linarith
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ closedBall x r := fun t ht => by
    simpa using (convex_closedBall x r).add_smul_sub_mem hz hy ht
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (z + s • (y - z)))
        ((fderiv ℝ f (z + t • (y - z))) (y - z)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt (fun s : ℝ => z + s • (y - z)) (y - z) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z
    exact ((hf _ (hseg_mem t ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_fd : ContinuousOn (fderiv ℝ f) (closedBall x r) :=
    fun w hw => ((hf w hw).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hcont_seg : ContinuousOn
      (fun t : ℝ => (fderiv ℝ f (z + t • (y - z))) (y - z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have haff : Continuous (fun t : ℝ => z + t • (y - z)) := by fun_prop
    exact (hcont_fd.comp haff.continuousOn hseg_mem).clm_apply continuousOn_const
  have hftc : f y - f z = ∫ t in (0 : ℝ)..1, (fderiv ℝ f (z + t • (y - z))) (y - z) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_seg.intervalIntegrable]
    simp
  have h1 : ‖f y - f z‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (z + t • (y - z))‖ₑ * ‖y - z‖ₑ ∂volume := by
    rw [hftc, intervalIntegral.integral_of_le zero_le_one]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun t => (fderiv ℝ f (z + t • (y - z))).le_opENorm (y - z))
  have hg_meas : Measurable (fun t : ℝ => ‖fderiv ℝ f (z + t • (y - z))‖ₑ * ‖y - z‖ₑ) :=
    (((measurable_fderiv ℝ f).comp (by fun_prop)).enorm).mul measurable_const
  calc ‖f y - f z‖ₑ ^ p
      ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (z + t • (y - z))‖ₑ * ‖y - z‖ₑ ∂volume) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (‖fderiv ℝ f (z + t • (y - z))‖ₑ * ‖y - z‖ₑ) ^ p ∂volume :=
        lintegral_Ioc_zero_one_rpow_le hp hg_meas
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (z + t • (y - z))‖ₑ ^ p * ‖y - z‖ₑ ^ p ∂volume := by
        refine lintegral_congr fun t => ENNReal.mul_rpow_of_nonneg _ _ hp0

private theorem affine_dilation_cov {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (f : E n → ℝ) (z : E n)
    {t : ℝ} (ht : 0 < t) {W : Set (E n)} (hW : MeasurableSet W) :
    ∫⁻ y in W, ‖fderiv ℝ f (z + t • (y - z))‖ₑ ^ p * ‖y - z‖ₑ ^ p ∂volume =
      ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
        ∫⁻ w in (fun y => z + t • (y - z)) '' W, ‖fderiv ℝ f w‖ₑ ^ p * ‖w - z‖ₑ ^ p ∂volume := by
  have hp0 : 0 ≤ p := by linarith
  set e : E n → E n := fun y => z + t • (y - z)
  set h : E n → ℝ≥0∞ := fun w => ‖fderiv ℝ f w‖ₑ ^ p * ‖w - z‖ₑ ^ p
  have hemb : MeasurableEmbedding e := by
    refine ((measurableEmbedding_addLeft z).comp
      (measurableEmbedding_const_smul₀ ht.ne')).comp ?_
    rw [show (fun y : E n => y - z) = fun y => y + (-z) from funext fun _ => sub_eq_add_neg _ _]
    exact measurableEmbedding_addRight (-z)
  have hh_meas : Measurable h :=
    ((measurable_fderiv ℝ f).enorm.pow_const p).mul
      ((continuous_id.sub continuous_const).enorm.measurable.pow_const p)
  have hG_meas : Measurable (fun y : E n => ‖fderiv ℝ f (e y)‖ₑ ^ p * ‖y - z‖ₑ ^ p) :=
    (((measurable_fderiv ℝ f).comp (by fun_prop)).enorm.pow_const p).mul
      ((continuous_id.sub continuous_const).enorm.measurable.pow_const p)
  have hmap : Measure.map e volume = ENNReal.ofReal ((t ^ n)⁻¹) • (volume : Measure (E n)) := by
    have hC : Measurable (fun y : E n => y - z) := measurable_id.sub_const z
    have hB : Measurable (fun w : E n => t • w) := measurable_id.const_smul t
    have hA : Measurable (fun u : E n => z + u) := measurable_id.const_add z
    have hcomp : e = (fun u => z + u) ∘ ((fun w => t • w) ∘ (fun y => y - z)) := rfl
    rw [hcomp, ← Measure.map_map hA (hB.comp hC), ← Measure.map_map hB hC,
      show (fun y : E n => y - z) = fun y => y + (-z) from funext fun _ => sub_eq_add_neg _ _,
      map_add_right_eq_self, Measure.map_addHaar_smul volume ht.ne', Measure.map_smul,
      map_add_left_eq_self]
    · congr 1
      rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
    · exact hA.aemeasurable
  have hset := setLIntegral_map (μ := (volume : Measure (E n)))
    (hemb.measurableSet_image.mpr hW) hh_meas hemb.measurable
  rw [hmap, setLIntegral_smul_measure, Set.preimage_image_eq W hemb.injective] at hset
  have hcov : ∫⁻ w in e '' W, h w ∂volume =
      ENNReal.ofReal (t ^ n) * ∫⁻ y in W, h (e y) ∂volume := by
    rw [← hset, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have hpt : ∀ y : E n,
      h (e y) = ENNReal.ofReal (t ^ p) * (‖fderiv ℝ f (e y)‖ₑ ^ p * ‖y - z‖ₑ ^ p) := fun y => by
    dsimp [h, e]
    rw [show z + t • (y - z) - z = t • (y - z) by abel, enorm_smul, Real.enorm_eq_ofReal ht.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.ofReal_rpow_of_pos ht]
    ring
  rw [hcov, setLIntegral_congr_fun hW (fun y _ => hpt y), lintegral_const_mul _ hG_meas,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have harith : t ^ (-((n : ℝ) + p)) * t ^ n * t ^ p = 1 := by
    rw [← Real.rpow_natCast t n, mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero]
  rw [harith, ENNReal.ofReal_one, one_mul]

private theorem tail_rpow_lintegral_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) {a : ℝ}
    (ha : 0 < a) :
    ∫⁻ t in Ioc a (1 : ℝ), ENNReal.ofReal (t ^ (-((n : ℝ) + p))) ∂volume ≤
      ENNReal.ofReal (a ^ (1 - (n : ℝ) - p) / ((n : ℝ) + p - 1)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ : 0 < (n : ℝ) + p - 1 := by linarith
  rcases le_or_gt a 1 with hle | hgt
  · have hcont : ContinuousOn (fun t : ℝ => t ^ (-((n : ℝ) + p))) (Icc a 1) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne'
    have hint : IntegrableOn (fun t : ℝ => t ^ (-((n : ℝ) + p))) (Ioc a 1) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a 1)] fun t : ℝ => t ^ (-((n : ℝ) + p)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg (lt_of_lt_of_le ha ht.1.le).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hle]
    refine ENNReal.ofReal_le_ofReal ?_
    have hne : -((n : ℝ) + p) ≠ -1 := by linarith
    have h0 : (0 : ℝ) ∉ uIcc a 1 := fun hm => by
      rcases mem_uIcc.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
    have hexp : -((n : ℝ) + p) + 1 = 1 - (n : ℝ) - p := by ring
    rw [hexp, Real.one_rpow]
    have hdiv : (1 - a ^ (1 - (n : ℝ) - p)) / (1 - (n : ℝ) - p) =
        (a ^ (1 - (n : ℝ) - p) - 1) / ((n : ℝ) + p - 1) := by
      have hden : 1 - (n : ℝ) - p = -((n : ℝ) + p - 1) := by ring
      rw [hden, div_neg]
      ring
    rw [hdiv, div_le_div_iff_of_pos_right hβ]
    linarith
  · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le

private theorem scale_integral_rpow_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (f : E n → ℝ)
    {D : ℝ} (hD : 0 < D) (z w : E n) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
        (ball z (D * t)).indicator (fun y => ‖fderiv ℝ f y‖ₑ ^ p * ‖y - z‖ₑ ^ p) w ∂volume ≤
      ENNReal.ofReal (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) *
        (‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ)))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ : 0 < (n : ℝ) + p - 1 := by linarith
  by_cases hwz : w = z
  · subst hwz
    have hzero : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
        (ball w (D * t)).indicator (fun y => ‖fderiv ℝ f y‖ₑ ^ p * ‖y - w‖ₑ ^ p) w ∂volume = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_).trans lintegral_zero
      by_cases hmem : w ∈ ball w (D * t)
      · simp [indicator_of_mem hmem, ENNReal.zero_rpow_of_pos hp0]
      · simp [indicator_of_notMem hmem]
    rw [hzero]
    exact zero_le
  · set d : ℝ := ‖w - z‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    set a : ℝ := d / D
    have ha : 0 < a := div_pos hd hD
    set c : ℝ≥0∞ := ‖fderiv ℝ f w‖ₑ ^ p * ‖w - z‖ₑ ^ p
    have hstep : ∀ t : ℝ, ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
        (ball z (D * t)).indicator (fun y => ‖fderiv ℝ f y‖ₑ ^ p * ‖y - z‖ₑ ^ p) w =
        c * (Ioi a).indicator (fun q : ℝ => ENNReal.ofReal (q ^ (-((n : ℝ) + p)))) t := fun t => by
      have hiff : w ∈ ball z (D * t) ↔ t ∈ Ioi a := by
        rw [mem_ball, dist_eq_norm, mem_Ioi]
        dsimp [a, d]
        rw [div_lt_iff₀ hD, mul_comm]
      by_cases hc_mem : w ∈ ball z (D * t)
      · rw [indicator_of_mem hc_mem, indicator_of_mem (hiff.mp hc_mem), mul_comm]
      · rw [indicator_of_notMem hc_mem, indicator_of_notMem (mt hiff.mpr hc_mem),
          mul_zero, mul_zero]
    have hg_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-((n : ℝ) + p)))) := by
      fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun t _ => hstep t),
      lintegral_const_mul _ (hg_meas.indicator measurableSet_Ioi),
      ← lintegral_indicator measurableSet_Ioc, indicator_indicator,
      show Ioc (0 : ℝ) 1 ∩ Ioi a = Ioc a 1 by rw [Ioc_inter_Ioi, max_eq_right ha.le],
      lintegral_indicator measurableSet_Ioc]
    refine (mul_le_mul' le_rfl (tail_rpow_lintegral_le hn hp ha)).trans (le_of_eq ?_)
    have hc_eq : c = ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (d ^ p) := by
      dsimp [c, d]
      rw [← ofReal_norm (w - z), ENNReal.ofReal_rpow_of_pos hd]
    have hreal : d ^ p * (a ^ (1 - (n : ℝ) - p) / ((n : ℝ) + p - 1)) =
        (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) * d ^ (1 - (n : ℝ)) := by
      have ha_pow : a ^ (1 - (n : ℝ) - p) = d ^ (1 - (n : ℝ) - p) * D ^ ((n : ℝ) + p - 1) := by
        dsimp [a]
        rw [Real.div_rpow hd.le hD.le, div_eq_mul_inv, ← Real.rpow_neg hD.le,
          show -(1 - (n : ℝ) - p) = (n : ℝ) + p - 1 by ring]
      rw [ha_pow]
      have hd_prod : d ^ p * d ^ (1 - (n : ℝ) - p) = d ^ (1 - (n : ℝ)) := by
        rw [← Real.rpow_add hd]
        congr 1
        ring
      calc d ^ p * (d ^ (1 - (n : ℝ) - p) * D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1))
          = (d ^ p * d ^ (1 - (n : ℝ) - p)) * (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) := by
              ring
        _ = (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) * d ^ (1 - (n : ℝ)) := by
              rw [hd_prod, mul_comm]
    rw [hc_eq, mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ d ^ p), hreal,
      ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1))]
    ring

/-- The Riesz-potential integrand `‖Df‖ ^ p * ‖y - z‖ ^ (1 - n)` is integrable on a closed ball
containing `z`, for `f` of class `C^1` there. -/
theorem integrableOn_closedBall_riesz_rpow {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {x z : E n} {r : ℝ} (hr : 0 < r) (hz : z ∈ closedBall x r) {f : E n → ℝ}
    (hf : ∀ y ∈ closedBall x r, ContDiffAt ℝ 1 f y) :
    IntegrableOn (fun y => ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ)))
      (closedBall x r) volume := by
  have hp0 : 0 ≤ p := by linarith
  have hcont_fd : ContinuousOn (fun y => ‖fderiv ℝ f y‖ ^ p) (closedBall x r) := by
    have hfd : ContinuousOn (fderiv ℝ f) (closedBall x r) :=
      fun y hy => ((hf y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact hfd.norm.rpow_const fun _ _ => Or.inr hp0
  have hsub : closedBall x r ⊆ ball z (3 * r) := fun y hy => by
    rw [mem_closedBall] at hy hz
    rw [mem_ball]
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ ≤ r + r := by rw [dist_comm x z]; exact add_le_add hy hz
      _ < 3 * r := by linarith
  have hker_ball : IntegrableOn (fun y : E n => ‖y - z‖ ^ (1 - (n : ℝ)))
      (ball z (3 * r)) volume := by
    have hmp : MeasurePreserving (fun w : E n => z + w) volume volume :=
      measurePreserving_add_left volume z
    rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft z)]
    have hpre : (fun w : E n => z + w) ⁻¹' ball z (3 * r) = ball (0 : E n) (3 * r) := by
      ext w
      simp [mem_ball, dist_eq_norm]
    have hcomp : ((fun y : E n => ‖y - z‖ ^ (1 - (n : ℝ))) ∘ fun w : E n => z + w) =
        fun w : E n => ‖w‖ ^ (1 - (n : ℝ)) := by
      funext w
      simp
    rw [hpre, hcomp]
    apply MeasureTheory.integrableOn_ball_of_norm_le_rpow (C := 1) (α := (n : ℝ) - 1)
      (by rwa [finrank_euclideanSpace_fin])
    · rw [finrank_euclideanSpace_fin]; linarith
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        show -((n : ℝ) - 1) = 1 - (n : ℝ) by ring, one_mul]
    · exact (measurable_norm.pow measurable_const).aestronglyMeasurable
  have hker : IntegrableOn (fun y : E n => ‖y - z‖ ^ (1 - (n : ℝ))) (closedBall x r) volume :=
    hker_ball.mono_set hsub
  simpa [mul_comm] using hker.mul_continuousOn hcont_fd (isCompact_closedBall x r)

/-- **Potential estimate on balls for $C^1$ functions** (Evans–Gariepy, Lemma 4.1, p. 164): for
each `1 ≤ p < ∞`, there exists a constant `C > 0`, depending only on `n` and `p`, such that
`∫_{B(x, r)} |f(y) - f(z)|^p dy ≤ C r^{n + p - 1} ∫_{B(x, r)} |Df(y)|^p |y - z|^{1 - n} dy`
for every closed ball `B(x, r) ⊂ ℝ^n` (`r > 0`), every `z ∈ B(x, r)`, and every `f` of class `C^1`
on `B(x, r)`. -/
theorem ball_potential_estimate_c1 (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ Metric.closedBall x r →
          ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
            (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y) →
            ∫ y in Metric.closedBall x r, |f y - f z| ^ p ≤
              C * r ^ ((n : ℝ) + p - 1) *
                ∫ y in Metric.closedBall x r,
                  ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x r _ z _ f _ => ?_⟩
    have hlhs : (fun y : E 0 => |f y - f z| ^ p) = fun _ => 0 := by
      funext y
      rw [Subsingleton.elim y z, sub_self, abs_zero, Real.zero_rpow hp0.ne']
    have hrhs : (fun y : E 0 => ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - ((0 : ℕ) : ℝ))) =
        fun _ => 0 := by
      funext y
      rw [Subsingleton.elim y z, sub_self, norm_zero]
      simp
    rw [hlhs, hrhs]
    simp
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hβ : 0 < (n : ℝ) + p - 1 := by linarith
    set C : ℝ := 3 ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)
    have hC : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC, fun x r hr z hz f hf => ?_⟩
    set W : Set (E n) := closedBall x r
    have hW_meas : MeasurableSet W := measurableSet_closedBall
    set D : ℝ := 3 * r
    have hD : 0 < D := by positivity
    have hW_sub : W ⊆ ball z D := fun y hy => by
      rw [mem_closedBall] at hy hz
      rw [mem_ball]
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ ≤ r + r := by rw [dist_comm x z]; exact add_le_add hy hz
        _ < 3 * r := by linarith
    have himg_sub : ∀ t ∈ Ioc (0 : ℝ) 1,
        (fun y => z + t • (y - z)) '' W ⊆ W ∩ ball z (D * t) := by
      rintro t ht w ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · dsimp [W]
        simpa using (convex_closedBall x r).add_smul_sub_mem hz hy ⟨ht.1.le, ht.2⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht.1, mul_comm]
        have hyd : ‖y - z‖ < D := by simpa [mem_ball, dist_eq_norm] using hW_sub hy
        exact mul_lt_mul_of_pos_right hyd ht.1
    set h : E n → ℝ≥0∞ := fun w => ‖fderiv ℝ f w‖ₑ ^ p * ‖w - z‖ₑ ^ p
    have hh_meas : Measurable h :=
      ((measurable_fderiv ℝ f).enorm.pow_const p).mul
        ((continuous_id.sub continuous_const).enorm.measurable.pow_const p)
    have hprod_meas1 : Measurable (fun q : E n × ℝ =>
        ‖fderiv ℝ f (z + q.2 • (q.1 - z))‖ₑ ^ p * ‖q.1 - z‖ₑ ^ p) :=
      (((measurable_fderiv ℝ f).comp (by fun_prop)).enorm.pow_const p).mul
        (((show Continuous (fun q : E n × ℝ => q.1 - z) by fun_prop).enorm).measurable.pow_const p)
    have hprod_meas2 : Measurable (fun q : ℝ × E n =>
        ENNReal.ofReal (q.1 ^ (-((n : ℝ) + p))) * (ball z (D * q.1)).indicator h q.2) := by
      refine Measurable.mul (by fun_prop) ?_
      have hind_eq : (fun q : ℝ × E n => (ball z (D * q.1)).indicator h q.2) =
          {q : ℝ × E n | dist q.2 z < D * q.1}.indicator (fun q => h q.2) := by
        funext q
        by_cases hq : dist q.2 z < D * q.1
        · rw [indicator_of_mem (mem_ball.mpr hq), indicator_of_mem hq]
        · rw [indicator_of_notMem (mt mem_ball.mp hq), indicator_of_notMem hq]
      rw [hind_eq]
      exact (hh_meas.comp measurable_snd).indicator (measurableSet_lt (by fun_prop) (by fun_prop))
    have hlin :
        ∫⁻ y in W, ‖f y - f z‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) *
            ∫⁻ w in W, ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ))) ∂volume := by
      calc ∫⁻ y in W, ‖f y - f z‖ₑ ^ p ∂volume
          ≤ ∫⁻ y in W, ∫⁻ t in Ioc (0 : ℝ) 1,
              ‖fderiv ℝ f (z + t • (y - z))‖ₑ ^ p * ‖y - z‖ₑ ^ p ∂volume ∂volume :=
            setLIntegral_mono' hW_meas fun y hy => segment_rpow_bound hp hf hz hy
        _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in W,
              ‖fderiv ℝ f (z + t • (y - z))‖ₑ ^ p * ‖y - z‖ₑ ^ p ∂volume ∂volume :=
            lintegral_lintegral_swap hprod_meas1.aemeasurable
        _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w in W,
              ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
                (ball z (D * t)).indicator h w ∂volume ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [affine_dilation_cov hp f z ht.1 hW_meas,
              lintegral_const_mul _ (hh_meas.indicator measurableSet_ball)]
            refine mul_le_mul' le_rfl ?_
            calc ∫⁻ w in (fun y => z + t • (y - z)) '' W, h w ∂volume
                ≤ ∫⁻ w in W ∩ ball z (D * t), h w ∂volume :=
                  lintegral_mono_set (himg_sub t ht)
              _ = ∫⁻ w in W, (ball z (D * t)).indicator h w ∂volume := by
                  rw [← lintegral_indicator (hW_meas.inter measurableSet_ball),
                    ← lintegral_indicator hW_meas, indicator_indicator]
        _ = ∫⁻ w in W, ∫⁻ t in Ioc (0 : ℝ) 1,
              ENNReal.ofReal (t ^ (-((n : ℝ) + p))) *
                (ball z (D * t)).indicator h w ∂volume ∂volume :=
            lintegral_lintegral_swap hprod_meas2.aemeasurable
        _ ≤ ∫⁻ w in W, ENNReal.ofReal (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) *
              (‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ)))) ∂volume :=
            setLIntegral_mono' hW_meas fun w _ => scale_integral_rpow_le hn hp f hD z w
        _ = ENNReal.ofReal (D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1)) *
              ∫⁻ w in W,
                ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ))) ∂volume :=
            lintegral_const_mul _ (((measurable_fderiv ℝ f).enorm.pow_const p).mul (by fun_prop))
    have hcont_f : ContinuousOn f W := fun y hy => (hf y hy).continuousAt.continuousWithinAt
    have hint_lhs : IntegrableOn (fun y => |f y - f z| ^ p) W volume :=
      ((hcont_f.sub continuousOn_const).abs.rpow_const
        fun _ _ => Or.inr hp0.le).integrableOn_compact (isCompact_closedBall x r)
    have hint_rhs : IntegrableOn (fun y => ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ)))
        W volume :=
      integrableOn_closedBall_riesz_rpow hn hp hr hz hf
    have hlhs_eq : ENNReal.ofReal (∫ y in W, |f y - f z| ^ p) =
        ∫⁻ y in W, ‖f y - f z‖ₑ ^ p ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun y => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    have hrhs_eq : ENNReal.ofReal (∫ w in W, ‖fderiv ℝ f w‖ ^ p * ‖w - z‖ ^ (1 - (n : ℝ))) =
        ∫⁻ w in W, ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ))) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ =>
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    have hconst_eq : D ^ ((n : ℝ) + p - 1) / ((n : ℝ) + p - 1) = C * r ^ ((n : ℝ) + p - 1) := by
      dsimp [D, C]
      rw [Real.mul_rpow (by norm_num) hr.le]
      ring
    have hrhs_nn : 0 ≤ C * r ^ ((n : ℝ) + p - 1) *
        ∫ w in W, ‖fderiv ℝ f w‖ ^ p * ‖w - z‖ ^ (1 - (n : ℝ)) := by
      refine mul_nonneg (by positivity) (integral_nonneg fun _ => ?_)
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
    rw [hlhs_eq, ENNReal.ofReal_mul (by positivity : 0 ≤ C * r ^ ((n : ℝ) + p - 1)),
      ← hconst_eq, hrhs_eq]
    exact hlin

end AnalysisBase.Sobolev
