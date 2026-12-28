/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.HarmonicUnimodal.Unimodal

/-!
# Cauchy–Fourier boundary representation of `f'(0)`

For `f` holomorphic on the unit disc with real part `u` continuous up to the boundary,
`Re (π e^{iφ} f'(0)) = ∫₀^{2π} (u(e^{iθ}) - c) cos(θ - φ) dθ` for every constant `c`.
-/

noncomputable section

namespace PDEBase.Elliptic

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

lemma complex_exp_mul_I_sub_mul_I (a b : ℝ) :
    Complex.exp ((a - b : ℝ) * Complex.I) =
      Complex.exp (a * Complex.I) * Complex.exp (-b * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma intervalIntegral_cos_sub_eq_zero (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - φ) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin (t - φ)) (Real.cos (θ - φ)) θ := fun θ _ => by
    have h := (Real.hasDerivAt_sin (θ - φ)).comp θ ((hasDerivAt_id θ).sub_const φ)
    rw [mul_one] at h; exact h
  have hint : IntervalIntegrable (fun θ => Real.cos (θ - φ)) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2π : Real.sin (2 * Real.pi - φ) = Real.sin (-φ) := by
    rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [h2π, zero_sub, sub_self]

lemma fourier_deriv_zero_formula_radius {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    r * (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ) := by
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr1
  have hf_cb : DifferentiableOn ℂ f (closedBall (0 : ℂ) r) := hf.mono hcb_sub
  have hcauchy : ∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ 2) • f z =
      (2 * Real.pi * Complex.I) * deriv f 0 := by
    simpa only [smul_eq_mul] using hf_cb.deriv_eq_smul_circleIntegral hr0
  have hgoursat : ∮ z in C((0 : ℂ), r), f z = 0 :=
    (hf_cb.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr0.le
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hπC_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_ne (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcauchy_eq :
      (Complex.I / (r : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      (2 * Real.pi * Complex.I) * deriv f 0 := by
    rw [← hcauchy, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap]
    dsimp only [circleMap]
    rw [zero_add, sub_zero, smul_eq_mul, smul_eq_mul]
    have hexp_inv : Complex.exp (-θ * Complex.I) = (Complex.exp (θ * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_inv]
    field_simp [hrC_ne, hI_ne, hexp_ne θ]
  have hr_deriv :
      (r : ℂ) * deriv f 0 = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) := by
    have hmul := congrArg (fun z : ℂ => ((r : ℂ) / (2 * Real.pi * Complex.I)) * z) hcauchy_eq
    have hL : (r : ℂ) / (2 * Real.pi * Complex.I) *
        ((Complex.I / (r : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I))) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) := by
      field_simp [hrC_ne, hπC_ne, hI_ne]
    have hR : (r : ℂ) / (2 * Real.pi * Complex.I) * ((2 * Real.pi * Complex.I) * deriv f 0) =
        (r : ℂ) * deriv f 0 := by
      field_simp [hπC_ne, hI_ne]
    rw [hL, hR] at hmul
    exact hmul.symm
  have hgoursat_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) = 0 := by
    have h0 : ((r : ℂ) * Complex.I) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) = 0 := by
      calc ((r : ℂ) * Complex.I) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I))
          = ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((r : ℂ) * Complex.exp (θ * Complex.I) * Complex.I) *
                f ((r : ℂ) * Complex.exp (θ * Complex.I)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ => by ring
        _ = ∮ z in C((0 : ℂ), r), f z := by
            rw [circleIntegral]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            rw [deriv_circleMap]
            dsimp only [circleMap]
            rw [zero_add, smul_eq_mul]
        _ = 0 := hgoursat
    exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hrC_ne hI_ne)
  have hf_cont_sphere : Continuous fun θ : ℝ => f ((r : ℂ) * Complex.exp (θ * Complex.I)) := by
    refine hf_cb.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
    simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0]
  have hint_pos : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)))
      volume 0 (2 * Real.pi) :=
    (Continuous.mul (by fun_prop) hf_cont_sphere).intervalIntegrable 0 (2 * Real.pi)
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-θ * Complex.I) *
          starRingEnd ℂ (f ((r : ℂ) * Complex.exp (θ * Complex.I))) = 0 := by
    have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_pos
    rw [hgoursat_int, map_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, mul_comm]
  have hint_f : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)))
      volume 0 (2 * Real.pi) :=
    (Continuous.mul (by fun_prop) hf_cont_sphere).intervalIntegrable 0 (2 * Real.pi)
  have hint_fc : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (-θ * Complex.I) *
        starRingEnd ℂ (f ((r : ℂ) * Complex.exp (θ * Complex.I))))
      volume 0 (2 * Real.pi) :=
    (Continuous.mul (by fun_prop) (Complex.continuous_conj.comp hf_cont_sphere)).intervalIntegrable
      0 (2 * Real.pi)
  have hr_deriv_real :
      (r : ℂ) * deriv f 0 = (Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) *
            (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
    have hsum : (r : ℂ) * deriv f 0 = (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I))) +
        (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) *
            starRingEnd ℂ (f ((r : ℂ) * Complex.exp (θ * Complex.I)))) := by
      rw [hr_deriv, hconj_int, mul_zero, add_zero]
    rw [hsum, ← mul_add, ← intervalIntegral.integral_add hint_f hint_fc]
    have hcomb :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-θ * Complex.I) * f ((r : ℂ) * Complex.exp (θ * Complex.I)) +
            Complex.exp (-θ * Complex.I) *
              starRingEnd ℂ (f ((r : ℂ) * Complex.exp (θ * Complex.I)))) =
        (2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-θ * Complex.I) *
            (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hmem : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        simp [mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1]
      rw [← mul_add, Complex.add_conj, ← hu_re _ hmem]
      push_cast; ring
    rw [hcomb, ← mul_assoc,
      (show (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) = (Real.pi : ℂ)⁻¹ by field_simp [hπC_ne])]
  have hrot := congrArg (fun z : ℂ => (Real.pi : ℂ) * Complex.exp (φ * Complex.I) * z)
    hr_deriv_real
  have hint_u : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (-θ * Complex.I) *
        (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ)) volume 0 (2 * Real.pi) := by
    have hu_cont_sphere : Continuous fun θ : ℝ =>
        (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
      refine Complex.continuous_ofReal.comp
        ((Complex.continuous_re.comp hf_cont_sphere).congr fun θ => ?_)
      have hmem : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        simp [mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1]
      exact (hu_re _ hmem).symm
    exact (Continuous.mul (by fun_prop) hu_cont_sphere).intervalIntegrable 0 (2 * Real.pi)
  have hint_rot : IntervalIntegrable
      (fun θ : ℝ => Complex.exp ((φ - θ : ℝ) * Complex.I) *
        (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ)) volume 0 (2 * Real.pi) := by
    simp only [complex_exp_mul_I_sub_mul_I, mul_assoc]
    exact hint_u.const_mul _
  have hrot_eq :
      (r : ℂ) * ((Real.pi : ℂ) * Complex.exp (φ * Complex.I) * deriv f 0) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((φ - θ : ℝ) * Complex.I) *
            (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
    calc (r : ℂ) * ((Real.pi : ℂ) * Complex.exp (φ * Complex.I) * deriv f 0)
        = (Real.pi : ℂ) * Complex.exp (φ * Complex.I) * ((r : ℂ) * deriv f 0) := by ring
      _ = (Real.pi : ℂ) * Complex.exp (φ * Complex.I) *
            ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-θ * Complex.I) *
                (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ)) := hrot
      _ = Complex.exp (φ * Complex.I) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-θ * Complex.I) *
              (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
          field_simp [hπC_ne]
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((φ - θ : ℝ) * Complex.I) *
              (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [complex_exp_mul_I_sub_mul_I, mul_assoc]
  have hre := congrArg Complex.re hrot_eq
  rw [Complex.re_ofReal_mul] at hre
  have hre_int := intervalIntegral.intervalIntegral_re hint_rot
  change _ = (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((φ - θ : ℝ) * Complex.I) *
        (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ)).re at hre_int
  rw [hre, ← hre_int]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change (Complex.exp ((φ - θ : ℝ) * Complex.I) *
      (u ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℂ)).re =
    u ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ)
  have hcos : Real.cos (φ - θ) = Real.cos (θ - φ) := by
    rw [← Real.cos_neg, neg_sub]
  rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos]

lemma fourier_deriv_zero_formula {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re) (φ c : ℝ) :
    (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (Complex.exp (θ * Complex.I)) - c) * Real.cos (θ - φ) := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_pos (n : ℕ) : 0 < r n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [r]; linarith
  have hr_lt1 (n : ℕ) : r n < 1 := by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp [Nat.cast_add]; ring
    simpa [r] using tendsto_const_nhds.sub h0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu_cont
  have hdom : Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ((r n : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ))
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (Complex.exp (θ * Complex.I)) * Real.cos (θ - φ))) := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => max M 0)
      (fun n => ?_) ?_ (fun n => Eventually.of_forall fun θ => ?_)
      (Eventually.of_forall fun θ => ?_)
    · have hc : Continuous fun θ : ℝ =>
          u ((r n : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ) :=
        Continuous.mul (hu_cont.comp_continuous (by fun_prop) fun θ => by
          simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I,
            abs_of_pos (hr_pos n), (hr_lt1 n).le]) (by fun_prop)
      exact hc.aestronglyMeasurable
    · exact (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi)
        (c := max M 0)).1
    · have hmem : (r n : ℂ) * Complex.exp (θ * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
        simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I,
          abs_of_pos (hr_pos n), (hr_lt1 n).le]
      calc ‖u ((r n : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ)‖
          = ‖u ((r n : ℂ) * Complex.exp (θ * Complex.I))‖ * |Real.cos (θ - φ)| := by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ M * 1 := mul_le_mul (hM _ hmem) (Real.abs_cos_le_one _) (abs_nonneg _)
              ((norm_nonneg _).trans (hM _ hmem))
        _ ≤ max M 0 := by rw [mul_one]; exact le_max_left _ _
    · have hpt : Tendsto (fun n : ℕ => (r n : ℂ) * Complex.exp (θ * Complex.I))
          atTop (𝓝 ((1 : ℂ) * Complex.exp (θ * Complex.I))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul tendsto_const_nhds
      rw [one_mul] at hpt
      have hu_lim : Tendsto (fun n : ℕ => u ((r n : ℂ) * Complex.exp (θ * Complex.I)))
          atTop (𝓝 (u (Complex.exp (θ * Complex.I)))) := by
        refine (hu_cont.continuousWithinAt ?_).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt
            (Eventually.of_forall fun n => ?_))
        · simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
        · simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I,
            abs_of_pos (hr_pos n), (hr_lt1 n).le]
      exact hu_lim.mul tendsto_const_nhds
  have hlhs_tend : Tendsto (fun n : ℕ =>
      r n * (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re)
      atTop (𝓝 (1 * (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re)) :=
    hr_tendsto.mul tendsto_const_nhds
  have heq_seq : (fun n : ℕ => r n * (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re) =
      fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ((r n : ℂ) * Complex.exp (θ * Complex.I)) * Real.cos (θ - φ) :=
    funext fun n => fourier_deriv_zero_formula_radius hf hu_re (hr_pos n) (hr_lt1 n) φ
  rw [heq_seq] at hlhs_tend
  have h0_eq : (Real.pi * Complex.exp (φ * Complex.I) * deriv f 0).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u (Complex.exp (θ * Complex.I)) * Real.cos (θ - φ) := by
    simpa only [one_mul] using tendsto_nhds_unique hlhs_tend hdom
  rw [h0_eq]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => u (Complex.exp (θ * Complex.I)) * Real.cos (θ - φ)) volume 0 (2 * Real.pi) :=
    (Continuous.mul (hu_cont.comp_continuous (by fun_prop) fun θ => by
      simp [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I])
      (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ : ℝ => c * Real.cos (θ - φ)) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hsub := intervalIntegral.integral_sub hint1 hint2
  have hc0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), c * Real.cos (θ - φ) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_sub_eq_zero, mul_zero]
  rw [hc0, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  ring

end PDEBase.Elliptic

end
