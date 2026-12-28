/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.MorreyC1Average
import AnalysisBase.Sobolev.BoxEndpointBounds

/-!
# Morrey's inequality and Poincaré's inequality on balls for $C^1$ functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), §4.5:
Lemma 4.1 (p. 164), Theorem 4.9 (Poincaré's inequality on balls) and Theorem 4.10 (Morrey's
inequality), for functions of class `C^1`.

* `AnalysisBase.Sobolev.ball_average_potential_estimate_c1`: the average of `|u - u(x)|` over a ball
  is bounded by the Riesz potential `∫_B |Du(y)| |y - x|^(1-n) dy`.
* `AnalysisBase.Sobolev.morrey_inequality_c1`: for `n < p < ∞` and `u ∈ C^1(ℝⁿ)`, the Hölder
  seminorm estimate `|u(x) - u(y)| ≤ C |x - y|^(1 - n/p) ‖Du‖_p` and the supremum bound
  `sup |u| ≤ C (‖u‖_p + ‖Du‖_p)`.
* `AnalysisBase.Sobolev.ball_poincare_c1`: `‖u - (u)_B‖_{L^p(B)} ≤ C r ‖Du‖_{L^p(B)}` for
  `1 ≤ p ≤ ∞`.

The finite-exponent proofs follow the book. At `p = ∞`, Poincaré uses the mean value
inequality on the convex ball and averaging, with constant `2`; this is a project proof of
the `C¹` case of Evans, *Partial Differential Equations* (2nd ed.), §5.8.1, Theorem 2.
The potential estimate is `ball_potential_estimate_c1`
(`AnalysisBase.Sobolev.BallPotentialEstimate`); Poincaré's inequality integrates it over the base
point (`MorreyC1Average`); Morrey's inequality combines it with Hölder's inequality and the polar
integral of `|y|^(-s)` (`MorreyC1Riesz`).
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The oscillation on a ball against the `L^q` norm of the gradient, for `q > n`: the Hölder step
in Evans–Gariepy's proof of Theorem 4.10. -/
theorem ball_oscillation_lintegral {n : ℕ} {q : ℝ} (hqn : (n : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E n → ℝ}, ContDiff ℝ 1 u → ∀ (x : E n) {r : ℝ}, 0 < r →
      ∫⁻ z in ball x r, ‖u z - u x‖ₑ ≤
        ENNReal.ofReal (K * r ^ ((n : ℝ) + (1 - (n : ℝ) / q))) *
          (∫⁻ z in ball x r, ‖fderiv ℝ u z‖ₑ ^ q) ^ (1 / q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun {u} hu x r hr => ?_⟩
    have h0 : ∀ z : E 0, ‖u z - u x‖ₑ = 0 := fun z => by
      rw [Subsingleton.elim z x, sub_self, enorm_zero]
    simp [h0]
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq1 : 1 < q := by linarith
    have hq0 : 0 < q := by linarith
    have hq1' : 0 < q - 1 := by linarith
    have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    obtain ⟨C0, hC0, hpot⟩ := lintegral_potential_estimate_ball n (le_refl (1 : ℝ))
    obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = q / (q - 1) := ⟨_, rfl⟩
    have hq'pos : 0 < q' := by rw [hq']; positivity
    have hpq : q.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq1, ?_⟩
      rw [hq']
      field_simp
      ring
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 - (n : ℝ)) * q' := ⟨_, rfl⟩
    have ha : -(n : ℝ) < a := by
      rw [ha_def, hq', mul_div_assoc', lt_div_iff₀ hq1']
      nlinarith
    have hsum : 0 < (n : ℝ) + a := by linarith
    obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = volume.real (ball (0 : E n) 1) := ⟨_, rfl⟩
    have hα : 0 < α := by
      rw [hα_def, measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
        measure_ball_lt_top.ne
    have hS : 0 < (n : ℝ) * α / ((n : ℝ) + a) := div_pos (by positivity) hsum
    refine ⟨C0 * ((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q'),
      mul_pos hC0 (Real.rpow_pos_of_pos hS _), fun {u} hu x r hr => ?_⟩
    have hu' : ∀ y ∈ closedBall x r, ContDiffAt ℝ 1 u y := fun y _ => hu.contDiffAt
    have h1 := hpot x hr (mem_closedBall_self hr.le) hu'
    simp only [ENNReal.rpow_one] at h1
    have hG_meas : Measurable fun y => ‖fderiv ℝ u y‖ₑ := (measurable_fderiv ℝ u).enorm
    have hker_meas : Measurable fun y : E n => ENNReal.ofReal (‖y - x‖ ^ (1 - (n : ℝ))) :=
      ((measurable_id.sub_const x).norm.pow_const _).ennreal_ofReal
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball x r)) hpq
      hG_meas.aemeasurable hker_meas.aemeasurable
    have hker : ∫⁻ y in ball x r, ENNReal.ofReal (‖y - x‖ ^ (1 - (n : ℝ))) ^ q' =
        ENNReal.ofReal ((n : ℝ) * α * (r ^ ((n : ℝ) + a) / ((n : ℝ) + a))) := by
      rw [hα_def]
      refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_ball_sub_norm_rpow hn ha x hr)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq'pos.le,
        ← Real.rpow_mul (norm_nonneg _), ha_def]
    have hexp : ((n : ℝ) + a) * (1 / q') = 1 - (n : ℝ) / q := by
      rw [ha_def, hq']
      field_simp
      ring
    have hkpow : ENNReal.ofReal ((n : ℝ) * α * (r ^ ((n : ℝ) + a) / ((n : ℝ) + a))) ^ (1 / q') =
        ENNReal.ofReal (((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q') * r ^ (1 - (n : ℝ) / q)) := by
      have hq'inv : 0 ≤ 1 / q' := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq'inv,
        show (n : ℝ) * α * (r ^ ((n : ℝ) + a) / ((n : ℝ) + a)) =
          ((n : ℝ) * α / ((n : ℝ) + a)) * r ^ ((n : ℝ) + a) by ring,
        Real.mul_rpow hS.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le, hexp]
    have hr_exp : r ^ ((n : ℝ) + 1 - 1) = r ^ (n : ℝ) := by
      rw [show (n : ℝ) + 1 - 1 = n by ring]
    calc ∫⁻ z in ball x r, ‖u z - u x‖ₑ
        ≤ ENNReal.ofReal (C0 * r ^ ((n : ℝ) + 1 - 1)) *
            ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (‖y - x‖ ^ (1 - (n : ℝ))) := h1
      _ ≤ ENNReal.ofReal (C0 * r ^ ((n : ℝ) + 1 - 1)) *
            ((∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ q) ^ (1 / q) *
              (∫⁻ y in ball x r, ENNReal.ofReal (‖y - x‖ ^ (1 - (n : ℝ))) ^ q') ^ (1 / q')) :=
          mul_le_mul' le_rfl hholder
      _ = ENNReal.ofReal (C0 * r ^ (n : ℝ)) *
            ((∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ q) ^ (1 / q) *
              ENNReal.ofReal (((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q') *
                r ^ (1 - (n : ℝ) / q))) := by
          rw [hker, hkpow, hr_exp]
      _ = ENNReal.ofReal (C0 * ((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q') *
            r ^ ((n : ℝ) + (1 - (n : ℝ) / q))) *
            (∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ q) ^ (1 / q) := by
          have hreal : C0 * r ^ (n : ℝ) * (((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q') *
              r ^ (1 - (n : ℝ) / q)) = C0 * ((n : ℝ) * α / ((n : ℝ) + a)) ^ (1 / q') *
                r ^ ((n : ℝ) + (1 - (n : ℝ) / q)) := by
            rw [Real.rpow_add hr]
            ring
          rw [← hreal, ENNReal.ofReal_mul (by positivity : 0 ≤ C0 * r ^ (n : ℝ))]
          ring

private lemma ball_fderiv_norm_le_top {n : ℕ} {x : E n} {r : ℝ} {u : E n → ℝ}
    (hu : ∀ y ∈ closedBall x r, ContDiffAt ℝ 1 u y)
    (hM : eLpNorm (fderiv ℝ u) ⊤ (volume.restrict (ball x r)) ≠ ⊤)
    {y : E n} (hy : y ∈ ball x r) :
    ‖fderiv ℝ u y‖ ≤ (eLpNorm (fderiv ℝ u) ⊤ (volume.restrict (ball x r))).toReal := by
  have hc : ContinuousOn (fderiv ℝ u) (ball x r) := fun z hz =>
    ((hu z (ball_subset_closedBall hz)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hb := BoxEndpoint.enorm_le_eLpNorm_top_restrict (μ := volume) hc hy
    (by rw [isOpen_ball.interior_eq]; exact subset_closure hy)
  rw [← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_iff_le_toReal hM).mp hb

private lemma ball_oscillation_of_fderiv_bound {n : ℕ} {x : E n} {r K : ℝ}
    {u : E n → ℝ} (hu : ∀ y ∈ closedBall x r, ContDiffAt ℝ 1 u y) (hK : 0 ≤ K)
    (hb : ∀ y ∈ ball x r, ‖fderiv ℝ u y‖ ≤ K)
    {y z : E n} (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    ‖u y - u z‖ ≤ 2 * r * K := by
  have hd : ‖y - z‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    have ht := dist_triangle y x z
    have hy' := mem_ball.mp hy
    have hz' := mem_ball.mp hz
    rw [dist_comm x z] at ht
    linarith
  calc
    ‖u y - u z‖ ≤ K * ‖y - z‖ :=
      (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hu w (ball_subset_closedBall hw)).differentiableAt one_ne_zero) hb hz hy
    _ ≤ K * (2 * r) := mul_le_mul_of_nonneg_left hd hK
    _ = 2 * r * K := by ring

private lemma ball_mean_bound_of_oscillation {n : ℕ} {x : E n} {r A : ℝ}
    (hr : 0 < r) {u : E n → ℝ} (hu : ContinuousOn u (closedBall x r))
    {y : E n} (hb : ∀ z ∈ ball x r, ‖u y - u z‖ ≤ A) :
    ‖u y - ⨍ z in ball x r, u z‖ ≤ A := by
  have hi : IntegrableOn u (ball x r) volume :=
    (hu.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hv : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have heq : u y - ⨍ z in ball x r, u z = ⨍ z in ball x r, u y - u z := by
    rw [setAverage_fun_sub (integrableOn_const (C := u y) measure_ball_lt_top.ne) hi,
      setAverage_const (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]
  rw [heq, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  calc
    (volume.real (ball x r))⁻¹ * ‖∫ z in ball x r, u y - u z‖
        ≤ (volume.real (ball x r))⁻¹ * (A * volume.real (ball x r)) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hb)
        (inv_nonneg.mpr hv.le)
    _ = A := by field_simp

/-- On a ball, bound the mean deviation for every `1 ≤ p ≤ ∞`. -/
theorem ball_poincare_c1 {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
          eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p
              (volume.restrict (Metric.ball x r)) ≤
            ENNReal.ofReal C * ENNReal.ofReal r *
              eLpNorm (fderiv ℝ u) p (volume.restrict (Metric.ball x r)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x r hr u _ => ?_⟩
    have hzero : (fun y : E 0 => u y - ⨍ z in ball x r, u z) = 0 := by
      funext y
      have havg : ⨍ z in ball x r, u z = u y := by
        have hc : (fun z : E 0 => u z) = fun _ => u y :=
          funext fun z => by rw [Subsingleton.elim z y]
        rw [hc]
        exact setAverage_const (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne _
      simp [havg]
    rw [hzero]
    simp
  · rcases eq_or_ne p ⊤ with rfl | hp_top
    · refine ⟨2, by norm_num, fun x r hr u hu => ?_⟩
      set M := eLpNorm (fderiv ℝ u) ⊤ (volume.restrict (ball x r))
      by_cases hM : M = ⊤
      · rw [hM, ENNReal.mul_top (mul_ne_zero (by norm_num)
          (ENNReal.ofReal_pos.mpr hr).ne')]
        exact le_top
      have hc : ContinuousOn u (closedBall x r) :=
        fun y hy => (hu y hy).continuousAt.continuousWithinAt
      have hb : ∀ y ∈ ball x r, ‖u y - ⨍ z in ball x r, u z‖ ≤ 2 * r * M.toReal :=
        fun y hy => ball_mean_bound_of_oscillation hr hc fun z hz =>
          ball_oscillation_of_fderiv_bound hu ENNReal.toReal_nonneg
            (fun w hw => ball_fderiv_norm_le_top hu hM hw) hy hz
      calc
        eLpNorm (fun y => u y - ⨍ z in ball x r, u z) ⊤ (volume.restrict (ball x r))
            ≤ ENNReal.ofReal (2 * r * M.toReal) :=
          BoxEndpoint.eLpNorm_top_restrict_le_of_forall measurableSet_ball
            ((hc.mono ball_subset_closedBall).sub continuousOn_const)
            (fun y hy => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb y hy))
        _ = ENNReal.ofReal 2 * ENNReal.ofReal r * M := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hM]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hq0 : 0 < p.toReal := lt_of_lt_of_le one_pos hq
      obtain ⟨D, hD, h⟩ := ball_poincare_lintegral hn hq
      refine ⟨D ^ (1 / p.toReal), Real.rpow_pos_of_pos hD _, fun x r hr u hu => ?_⟩
      have hcont : ContinuousOn u (closedBall x r) :=
        fun y hy => (hu y hy).continuousAt.continuousWithinAt
      have hm1 : AEStronglyMeasurable (fun y => u y - ⨍ z in ball x r, u z)
          (volume.restrict (ball x r)) :=
        ((hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).sub
          aestronglyMeasurable_const
      have hm2 : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict (ball x r)) :=
        (measurable_fderiv ℝ u).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm1,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm2]
      have hk : (D * r ^ p.toReal) ^ (1 / p.toReal) = D ^ (1 / p.toReal) * r := by
        rw [Real.mul_rpow hD.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
          mul_one_div_cancel hq0.ne', Real.rpow_one]
      calc (∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z‖ₑ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (ENNReal.ofReal (D * r ^ p.toReal) *
              ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (h x hr hu) (by positivity)
        _ = ENNReal.ofReal (D ^ (1 / p.toReal) * r) *
              (∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hk]
        _ = ENNReal.ofReal (D ^ (1 / p.toReal)) * ENNReal.ofReal r *
              (∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [ENNReal.ofReal_mul (by positivity)]

/-- The average oscillation on a ball is bounded by the derivative potential. -/
theorem ball_average_potential_estimate_c1 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
          ⨍ y in Metric.ball x r, |u y - u x| ≤
            C * ∫ y in Metric.ball x r, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x r _ u _ => ?_⟩
    have h1 : (fun y : E 0 => |u y - u x|) = 0 := funext fun y => by
      rw [Subsingleton.elim y x]
      simp
    have h2 : (fun y : E 0 => ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - ((0 : ℕ) : ℝ))) = 0 :=
      funext fun y => by
        rw [Subsingleton.elim y x]
        simp
    rw [h1, h2]
    simp [MeasureTheory.average]
  · have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    obtain ⟨C0, hC0, hpot⟩ := ball_potential_estimate_c1 n (le_refl (1 : ℝ))
    obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = volume.real (ball (0 : E n) 1) := ⟨_, rfl⟩
    have hα : 0 < α := by
      rw [hα_def, measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
        measure_ball_lt_top.ne
    refine ⟨C0 / α, by positivity, fun x r hr u hu => ?_⟩
    have hBvol : volume.real (ball x r) = r ^ n * α := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, hα_def, measureReal_def]
    have hcb := hpot x hr (mem_closedBall_self hr.le) hu
    simp only [Real.rpow_one] at hcb
    have hrn : r ^ ((n : ℝ) + 1 - 1) = r ^ n := by
      rw [show (n : ℝ) + 1 - 1 = n by ring, Real.rpow_natCast]
    rw [hrn] at hcb
    rw [setAverage_eq, hBvol, setIntegral_congr_set (ball_ae_eq_closedBall hn x r),
      setIntegral_congr_set (ball_ae_eq_closedBall hn x r), smul_eq_mul]
    calc (r ^ n * α)⁻¹ * ∫ y in closedBall x r, |u y - u x|
        ≤ (r ^ n * α)⁻¹ * (C0 * r ^ n *
            ∫ y in closedBall x r, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = C0 / α * ∫ y in closedBall x r, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n : ℝ)) := by
          field_simp

/-- For finite exponents above the dimension, bound oscillation and the uniform norm. -/
theorem morrey_inequality_c1 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) :
    let γ : ℝ := 1 - (n : ℝ) / p.toReal
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u →
        (∀ x y : EuclideanSpace ℝ (Fin n),
          ‖u x - u y‖ₑ ≤
            ENNReal.ofReal C * ‖x - y‖ₑ ^ γ * eLpNorm (fderiv ℝ u) p volume) ∧
        (⨆ x : EuclideanSpace ℝ (Fin n), ‖u x‖ₑ) ≤
          ENNReal.ofReal C * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
  intro γ
  have hqn : (n : ℝ) < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hp_top).mpr hp
    simpa using this
  have hq0 : 0 < p.toReal := lt_of_le_of_lt (Nat.cast_nonneg n) hqn
  have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
  obtain ⟨K, hK, hosc⟩ := ball_oscillation_lintegral hqn
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = volume.real (ball (0 : E n) 1) := ⟨_, rfl⟩
  have hα : 0 < α := by
    rw [hα_def, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne
  have hvol : ∀ (c : E n) {ρ : ℝ}, 0 < ρ → volume (ball c ρ) = ENNReal.ofReal (ρ ^ n * α) := by
    intro c ρ hρ
    rw [Measure.addHaar_ball_of_pos volume c hρ, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hα_def, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨C1, hC1_def⟩ : ∃ C1 : ℝ, C1 = 2 ^ (n + 1) * K / α := ⟨_, rfl⟩
  obtain ⟨C2, hC2_def⟩ : ∃ C2 : ℝ,
      C2 = α⁻¹ * K + α⁻¹ * α ^ (1 - 1 / p.toReal) + (α ^ (1 / p.toReal))⁻¹ := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by rw [hC1_def]; positivity
  have hC2 : 0 < C2 := by rw [hC2_def]; positivity
  refine ⟨C1 + C2, add_pos hC1 hC2, fun {u} hu => ?_⟩
  have hAball : ∀ (x : E n) (r : ℝ),
      (∫⁻ z in ball x r, ‖fderiv ℝ u z‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
        eLpNorm (fderiv ℝ u) p volume := fun x r => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (measurable_fderiv ℝ u).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  have hosc' : ∀ (x : E n) {r : ℝ}, 0 < r → ∫⁻ z in ball x r, ‖u z - u x‖ₑ ≤
      ENNReal.ofReal (K * r ^ ((n : ℝ) + γ)) * eLpNorm (fderiv ℝ u) p volume :=
    fun x r hr => (hosc hu x hr).trans (mul_le_mul' le_rfl (hAball x r))
  have hmeas : ∀ x : E n, Measurable fun z => ‖u z - u x‖ₑ := fun x =>
    (hu.continuous.sub continuous_const).enorm.measurable
  have hpt : ∀ x y z : E n, ‖u x - u y‖ₑ ≤ ‖u z - u x‖ₑ + ‖u z - u y‖ₑ := fun x y z => by
    calc ‖u x - u y‖ₑ = ‖(u z - u y) - (u z - u x)‖ₑ := by congr 1; ring
      _ ≤ ‖u z - u y‖ₑ + ‖u z - u x‖ₑ := enorm_sub_le
      _ = _ := add_comm _ _
  have ha : ∀ x y : E n, ‖u x - u y‖ₑ ≤
      ENNReal.ofReal C1 * ‖x - y‖ₑ ^ γ * eLpNorm (fderiv ℝ u) p volume := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    have hr0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hr0]
    set r : ℝ := ‖x - y‖ with hr_def
    set m : E n := (1 / 2 : ℝ) • (x + y) with hm
    have hmx : dist m x = r / 2 := by
      rw [dist_eq_norm, show m - x = (1 / 2 : ℝ) • (y - x) by rw [hm]; module, norm_smul,
        norm_sub_rev, Real.norm_of_nonneg (by norm_num)]
      ring
    have hmy : dist m y = r / 2 := by
      rw [dist_eq_norm, show m - y = (1 / 2 : ℝ) • (x - y) by rw [hm]; module, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      ring
    have hWx : ball m (r / 2) ⊆ ball x r := fun z hz => by
      rw [mem_ball] at hz ⊢
      have := dist_triangle z m x
      rw [hmx] at this
      linarith
    have hWy : ball m (r / 2) ⊆ ball y r := fun z hz => by
      rw [mem_ball] at hz ⊢
      have := dist_triangle z m y
      rw [hmy] at this
      linarith
    have hV : volume (ball m (r / 2)) = ENNReal.ofReal ((r / 2) ^ n * α) :=
      hvol m (by positivity)
    have hV0 : volume (ball m (r / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume m (by positivity)).ne'
    have hVt : volume (ball m (r / 2)) ≠ ∞ := measure_ball_lt_top.ne
    have h1 : ‖u x - u y‖ₑ * volume (ball m (r / 2)) ≤
        ENNReal.ofReal (K * r ^ ((n : ℝ) + γ)) * eLpNorm (fderiv ℝ u) p volume +
          ENNReal.ofReal (K * r ^ ((n : ℝ) + γ)) * eLpNorm (fderiv ℝ u) p volume := by
      calc ‖u x - u y‖ₑ * volume (ball m (r / 2))
          = ∫⁻ _ in ball m (r / 2), ‖u x - u y‖ₑ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in ball m (r / 2), (‖u z - u x‖ₑ + ‖u z - u y‖ₑ) :=
            lintegral_mono fun z => hpt x y z
        _ = (∫⁻ z in ball m (r / 2), ‖u z - u x‖ₑ) + ∫⁻ z in ball m (r / 2), ‖u z - u y‖ₑ :=
            lintegral_add_left (hmeas x) _
        _ ≤ (∫⁻ z in ball x r, ‖u z - u x‖ₑ) + ∫⁻ z in ball y r, ‖u z - u y‖ₑ :=
            add_le_add (lintegral_mono_set hWx) (lintegral_mono_set hWy)
        _ ≤ _ := add_le_add (hosc' x hr0) (hosc' y hr0)
    have h2 := (ENNReal.mul_le_iff_le_inv hV0 hVt).mp
      ((mul_comm (volume (ball m (r / 2))) ‖u x - u y‖ₑ).le.trans h1)
    refine h2.trans (le_of_eq ?_)
    have hw : 0 < (r / 2) ^ n * α := by positivity
    have hX : 0 ≤ K * r ^ ((n : ℝ) + γ) := by positivity
    have hreal : ((r / 2) ^ n * α)⁻¹ * (K * r ^ ((n : ℝ) + γ) + K * r ^ ((n : ℝ) + γ)) =
        C1 * r ^ γ := by
      rw [hC1_def, Real.rpow_add hr0, Real.rpow_natCast, div_pow]
      field_simp
      ring
    rw [hV, ← ENNReal.ofReal_inv_of_pos hw]
    calc ENNReal.ofReal ((r / 2) ^ n * α)⁻¹ *
          (ENNReal.ofReal (K * r ^ ((n : ℝ) + γ)) * eLpNorm (fderiv ℝ u) p volume +
            ENNReal.ofReal (K * r ^ ((n : ℝ) + γ)) * eLpNorm (fderiv ℝ u) p volume)
        = ENNReal.ofReal (((r / 2) ^ n * α)⁻¹ * (K * r ^ ((n : ℝ) + γ) +
            K * r ^ ((n : ℝ) + γ))) * eLpNorm (fderiv ℝ u) p volume := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((r / 2) ^ n * α)⁻¹),
            ENNReal.ofReal_add hX hX]
          ring
      _ = ENNReal.ofReal C1 * ENNReal.ofReal (r ^ γ) * eLpNorm (fderiv ℝ u) p volume := by
          rw [hreal, ENNReal.ofReal_mul hC1.le]
  have hb : ∀ x : E n, ‖u x‖ₑ ≤
      ENNReal.ofReal C2 * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
    intro x
    have hV : volume (ball x 1) = ENNReal.ofReal α := by
      rw [hvol x one_pos, one_pow, one_mul]
    have hV0 : volume (ball x 1) ≠ 0 := (Metric.measure_ball_pos volume x one_pos).ne'
    have hVt : volume (ball x 1) ≠ ∞ := measure_ball_lt_top.ne
    have hC2a : α⁻¹ * K ≤ C2 := by
      have : 0 < α⁻¹ * α ^ (1 - 1 / p.toReal) := by positivity
      have : 0 < (α ^ (1 / p.toReal))⁻¹ := by positivity
      rw [hC2_def]; linarith
    have hC2b : α⁻¹ * α ^ (1 - 1 / p.toReal) ≤ C2 := by
      have : 0 < α⁻¹ * K := by positivity
      have : 0 < (α ^ (1 / p.toReal))⁻¹ := by positivity
      rw [hC2_def]; linarith
    have hC2c : (α ^ (1 / p.toReal))⁻¹ ≤ C2 := by
      have : 0 < α⁻¹ * K := by positivity
      have : 0 < α⁻¹ * α ^ (1 - 1 / p.toReal) := by positivity
      rw [hC2_def]; linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- dimension zero: `ℝ⁰` is a point
      have hc : ∀ z : E 0, ‖u z‖ₑ ^ p.toReal = ‖u x‖ₑ ^ p.toReal := fun z => by
        rw [Subsingleton.elim z x]
      have hlow : ‖u x‖ₑ * ENNReal.ofReal (α ^ (1 / p.toReal)) ≤ eLpNorm u p volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hu.continuous.aestronglyMeasurable]
        calc ‖u x‖ₑ * ENNReal.ofReal (α ^ (1 / p.toReal))
            = (‖u x‖ₑ ^ p.toReal * volume (ball x 1)) ^ (1 / p.toReal) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hq0.ne', ENNReal.rpow_one, hV,
                ENNReal.ofReal_rpow_of_pos hα]
          _ = (∫⁻ z in ball x 1, ‖u z‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [setLIntegral_congr_fun measurableSet_ball (fun z _ => hc z),
                setLIntegral_const]
          _ ≤ _ := ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      have hpos : 0 < α ^ (1 / p.toReal) := Real.rpow_pos_of_pos hα _
      have hle : ‖u x‖ₑ ≤ ENNReal.ofReal ((α ^ (1 / p.toReal))⁻¹) * eLpNorm u p volume := by
        rw [ENNReal.ofReal_inv_of_pos hpos]
        exact (ENNReal.mul_le_iff_le_inv (by simpa using hpos) ENNReal.ofReal_ne_top).mp
          (by rw [mul_comm]; exact hlow)
      calc ‖u x‖ₑ ≤ ENNReal.ofReal ((α ^ (1 / p.toReal))⁻¹) * eLpNorm u p volume := hle
        _ ≤ ENNReal.ofReal C2 * eLpNorm u p volume :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hC2c) le_rfl
        _ ≤ _ := mul_le_mul' le_rfl le_self_add
    · have hp1 : (1 : ℝ≥0∞) ≤ p := (Nat.one_le_cast.mpr hn).trans hp.le
      have hL1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x 1))
        (f := u) hp1 hu.continuous.aestronglyMeasurable
      rw [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ, hV,
        ENNReal.ofReal_rpow_of_pos hα,
        eLpNorm_one_eq_lintegral_enorm hu.continuous.aestronglyMeasurable] at hL1
      have hL2 : eLpNorm u p (volume.restrict (ball x 1)) ≤ eLpNorm u p volume :=
        eLpNorm_mono_measure u Measure.restrict_le_self
      have hpt' : ∀ z, ‖u x‖ₑ ≤ ‖u z - u x‖ₑ + ‖u z‖ₑ := fun z => by
        calc ‖u x‖ₑ = ‖u z - (u z - u x)‖ₑ := by congr 1; ring
          _ ≤ ‖u z‖ₑ + ‖u z - u x‖ₑ := enorm_sub_le
          _ = _ := add_comm _ _
      have hosc1 := hosc' x one_pos
      rw [Real.one_rpow, mul_one] at hosc1
      have h1 : ‖u x‖ₑ * volume (ball x 1) ≤
          ENNReal.ofReal K * eLpNorm (fderiv ℝ u) p volume +
            eLpNorm u p volume * ENNReal.ofReal (α ^ (1 - 1 / p.toReal)) := by
        calc ‖u x‖ₑ * volume (ball x 1) = ∫⁻ _ in ball x 1, ‖u x‖ₑ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ z in ball x 1, (‖u z - u x‖ₑ + ‖u z‖ₑ) := lintegral_mono fun z => hpt' z
          _ = (∫⁻ z in ball x 1, ‖u z - u x‖ₑ) + ∫⁻ z in ball x 1, ‖u z‖ₑ :=
              lintegral_add_left (hmeas x) _
          _ ≤ _ := add_le_add hosc1 (hL1.trans (mul_le_mul' hL2 le_rfl))
      have h2 := (ENNReal.mul_le_iff_le_inv hV0 hVt).mp
        ((mul_comm (volume (ball x 1)) ‖u x‖ₑ).le.trans h1)
      refine h2.trans ?_
      rw [hV, ← ENNReal.ofReal_inv_of_pos hα]
      calc ENNReal.ofReal α⁻¹ * (ENNReal.ofReal K * eLpNorm (fderiv ℝ u) p volume +
            eLpNorm u p volume * ENNReal.ofReal (α ^ (1 - 1 / p.toReal)))
          = ENNReal.ofReal (α⁻¹ * K) * eLpNorm (fderiv ℝ u) p volume +
            ENNReal.ofReal (α⁻¹ * α ^ (1 - 1 / p.toReal)) * eLpNorm u p volume := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal C2 * eLpNorm (fderiv ℝ u) p volume +
            ENNReal.ofReal C2 * eLpNorm u p volume :=
            add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hC2a) le_rfl)
              (mul_le_mul' (ENNReal.ofReal_le_ofReal hC2b) le_rfl)
        _ = _ := by ring
  refine ⟨fun x y => (ha x y).trans ?_, iSup_le fun x => (hb x).trans ?_⟩
  · exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

end AnalysisBase.Sobolev
