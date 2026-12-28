/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Power kernels on Euclidean balls

Helper material for `AnalysisBase.Sobolev.MorreyC1`, following Evans–Gariepy, *Measure Theory and
Fine Properties of Functions* (revised ed. 2015), §4.5.

* `lintegral_ball_sub_norm_rpow`: for `n ≥ 1` and `-n < a`, the integral of `‖z - x‖ ^ a` over the
  ball `B(x, r)` is `n α(n) r ^ (n + a) / (n + a)`, where `α(n)` is the volume of the unit ball.
  This is the polar-coordinates computation used for the Riesz kernels `|z - x| ^ (1 - n)` and for
  the Hölder step in Morrey's inequality.
* `lintegral_rpow_le_measure_mul`: Jensen's inequality for the lower integral on a measure space.
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Polar coordinates: the integral of a power of the norm over a ball centred at the origin. -/
theorem lintegral_ball_zero_norm_rpow {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : -(n : ℝ) < a)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ w in ball (0 : E n) r, ENNReal.ofReal (‖w‖ ^ a) =
      ENNReal.ofReal ((n : ℝ) * volume.real (ball (0 : E n) 1) *
        (r ^ ((n : ℝ) + a) / ((n : ℝ) + a))) := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hint : IntegrableOn (fun w : E n => ‖w‖ ^ a) (ball 0 r) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -a)
      (by rw [hdim]; exact hn) (by rw [hdim]; linarith) ?_ ?_
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg, one_mul]
    · exact (measurable_norm.pow_const a).aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  have h1 : ∫ w in ball (0 : E n) r, ‖w‖ ^ a =
      ∫ w : E n, (Iio r).indicator (fun t : ℝ => t ^ a) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Set.indicator, mem_ball_zero_iff, mem_Iio]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • (Iio r).indicator (fun t : ℝ => t ^ a) y =
      r ^ ((n : ℝ) + a) / ((n : ℝ) + a) := by
    have hcongr : ∀ y ∈ Ioi (0 : ℝ), y ^ (n - 1) • (Iio r).indicator (fun t : ℝ => t ^ a) y =
        (Iio r).indicator (fun y : ℝ => y ^ ((n : ℝ) - 1 + a)) y := by
      intro y hy
      have hy0 : 0 < y := hy
      by_cases hyr : y < r
      · simp only [indicator_of_mem (mem_Iio.mpr hyr), smul_eq_mul]
        rw [Real.rpow_add hy0, show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn, Nat.cast_one], Real.rpow_natCast]
      · simp [indicator_of_notMem (show y ∉ Iio r from hyr)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith))]
    rw [show (n : ℝ) - 1 + a + 1 = n + a by ring, Real.zero_rpow (by linarith), sub_zero]
  rw [h1, integral_fun_norm_addHaar volume (fun t : ℝ => (Iio r).indicator (fun t : ℝ => t ^ a) t),
    hdim, h2, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Polar coordinates: the integral of a power of the distance to `x` over the ball `B(x, r)`. -/
theorem lintegral_ball_sub_norm_rpow {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : -(n : ℝ) < a)
    (x : E n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball x r, ENNReal.ofReal (‖z - x‖ ^ a) =
      ENNReal.ofReal ((n : ℝ) * volume.real (ball (0 : E n) 1) *
        (r ^ ((n : ℝ) + a) / ((n : ℝ) + a))) := by
  have hmp : MeasurePreserving (fun z : E n => z - x) volume volume :=
    measurePreserving_sub_right volume x
  have hpre : (fun z : E n => z - x) ⁻¹' ball (0 : E n) r = ball x r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rw [← lintegral_ball_zero_norm_rpow hn ha hr, ← hpre]
  exact hmp.setLIntegral_comp_preimage measurableSet_ball
    (f := fun w : E n => ENNReal.ofReal (‖w‖ ^ a))
    ((measurable_norm.pow_const a).ennreal_ofReal)

/-- Open and closed balls in `ℝⁿ` (`n ≥ 1`) agree almost everywhere. -/
theorem ball_ae_eq_closedBall {n : ℕ} (hn : 0 < n) (x : E n) (r : ℝ) :
    ball x r =ᵐ[volume] closedBall x r := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]) measurableSet_ball.nullMeasurableSet
    measure_closedBall_lt_top.ne

/-- Jensen's inequality for the lower integral: `(∫ g)^p ≤ μ(univ)^(p-1) ∫ g^p` for `p ≥ 1`. -/
theorem lintegral_rpow_le_measure_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    (hp : 1 ≤ p) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · set q : ℝ := p / (p - 1)
    have hsub : 0 < p - 1 := by linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      dsimp [q]
      field_simp
      ring
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have hone : (∫⁻ _ : α, (1 : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) = μ univ ^ ((p - 1) / p) := by
      have hq0 : 0 < q := hpq.symm.pos
      simp only [ENNReal.one_rpow, lintegral_const, one_mul]
      congr 1
      dsimp [q]
      field_simp
    have hle1 : ∫⁻ t, g t ∂μ ≤ (∫⁻ t, g t ^ p ∂μ) ^ (1 / p) * μ univ ^ ((p - 1) / p) := by
      calc ∫⁻ t, g t ∂μ = ∫⁻ t, g t * 1 ∂μ := by simp
        _ ≤ (∫⁻ t, g t ^ p ∂μ) ^ (1 / p) * (∫⁻ _ : α, (1 : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) := hhold
        _ = _ := by rw [hone]
    calc (∫⁻ t, g t ∂μ) ^ p
        ≤ ((∫⁻ t, g t ^ p ∂μ) ^ (1 / p) * μ univ ^ ((p - 1) / p)) ^ p :=
          ENNReal.rpow_le_rpow hle1 hp0.le
      _ = μ univ ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', div_mul_cancel₀ _ hp0.ne', ENNReal.rpow_one, mul_comm]

end AnalysisBase.Sobolev
