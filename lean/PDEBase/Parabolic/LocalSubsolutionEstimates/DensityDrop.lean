/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.DensityDropStep
import PDEBase.Parabolic.LocalSubsolutionEstimates.SubsolMollification

/-!
# Density drop for nonnegative subsolutions, and the uniform-radius pair bound
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

lemma laplacian_const_sub {n : ℕ} (c : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g y) :
    ContDiffAt ℝ 2 (fun z ↦ c - g z) y ∧
      Laplacian.laplacian (fun z ↦ c - g z) y = -Laplacian.laplacian g y := by
  have hcd : ContDiffAt ℝ 2 (fun z ↦ c - g z) y := contDiffAt_const.sub hg
  refine ⟨hcd, ?_⟩
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hev : fderiv ℝ (fun z ↦ c - g z) =ᶠ[𝓝 y] fun z ↦ -fderiv ℝ g z := by
    filter_upwards [hV_open.mem_nhds hyV] with z hz
    have hdz : DifferentiableAt ℝ g z :=
      ((hU_cd.mono hVU z hz).contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by norm_num)
    exact (hdz.hasFDerivAt.const_sub c).fderiv
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsec := hdf2.hasFDerivAt.neg.congr_of_eventuallyEq hev
  have hdf2_sub : DifferentiableAt ℝ (fderiv ℝ fun z ↦ c - g z) y :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change Laplacian.laplacian (fun z ↦ c - g z) y = -Laplacian.laplacian g y
  rw [laplacian_eq_sum_fderiv_fderiv hdf2_sub, laplacian_eq_sum_fderiv_fderiv hdf2,
    hsec.fderiv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

lemma parabolic_posPart_density_drop_Ioo {n : ℕ} (hn : 0 < n)
    {d R C_sub M τ_lo τ₀ : ℝ} (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C_sub) (hM : 0 < M)
    (hspan : τ₀ - τ_lo = parabAspect n d * R ^ 2) {x₀ : EuclideanSpace ℝ (Fin n)}
        {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
    (hf_le : ∀ y ∈ closedBall x₀ R, ∀ τ ∈ Icc τ_lo τ₀, f y τ ≤ M)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ ball x₀ (R / 32))
    (hE_vol : volume (ball x₀ (R / 32)) ≤ 2 * volume E) (hE_nonpos : ∀ y ∈ E, f y τ_lo ≤ 0) :
    ∀ x ∈ closedBall x₀ (R / 4), ∀ τ ∈ Ioo (τ₀ - parabAspect n d * R ^ 2 / 8) τ₀,
      f x τ ≤ (1 - parabTheta n) * M + C_sub * (parabAspect n d * R ^ 2) := by
  set S_R : ℝ := parabAspect n d * R ^ 2
  have hS_pos : 0 < S_R := mul_pos (parabAspect_pos hn hd) (sq_pos_of_pos hR)
  have hτ_lt : τ_lo < τ₀ := by linarith
  have hcp_unif : UniformContinuousOn (Function.uncurry f) (closedBall x₀ R ×ˢ Icc τ_lo τ₀) :=
    ((isCompact_closedBall x₀ R).prod isCompact_Icc).uniformContinuousOn_of_continuous hf.hcont
  intro x hx τ hτ
  refine le_of_forall_pos_le_add fun ξ hξ ↦ ?_
  set η' : ℝ := min (M / 2) (ξ / 4)
  have hη'_pos : 0 < η' := lt_min (half_pos hM) (by positivity)
  have hη'_le_M : η' ≤ M / 2 := min_le_left _ _
  have hη'_le_ξ : η' ≤ ξ / 4 := min_le_right _ _
  set ε : ℝ := ξ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp hcp_unif η' hη'_pos
  set δ : ℝ := min (δ₀ / 2) (S_R / 32)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hδ_lt16 : δ < S_R / 16 := (min_le_right _ _).trans_lt (by linarith)
  have hδ_lt : τ_lo + δ < τ₀ := by linarith
  have hdiff_le : ∀ y ∈ closedBall x₀ R, ∀ r ∈ Icc τ_lo τ₀, ∀ s ∈ Icc τ_lo τ₀,
      |r - s| ≤ δ → |f y r - f y s| ≤ η' := fun y hy r hr s hs hrs ↦ by
    have hdist : dist (y, r) (y, s) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hrs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
    exact (huc (y, r) ⟨hy, hr⟩ (y, s) ⟨hy, hs⟩ hdist).le
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    ∫ s in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - s) / δ) * convexPosApprox ε (f y s)
  obtain ⟨hv_cont, _, hv_reg⟩ :=
    mollified_convex_subsol_props hd hR hC hτ_lt hε hδ hδ_lt hf
  have hv_le_M : ∀ y ∈ closedBall x₀ R, ∀ t ∈ Icc (τ_lo + δ) τ₀, v y t ≤ M := fun y hy t ht ↦ by
    have hc_le : ∫ s in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - s) / δ) * convexPosApprox ε (f y s) ≤
        ∫ s in τ_lo..τ₀, (δ⁻¹ * mollC1 ((t - s) / δ)) * M := by
      refine intervalIntegral.integral_mono_on hτ_lt.le ?_ ?_ fun s hs ↦ ?_
      · have hfc : ContinuousOn (fun s ↦ f y s) (Icc τ_lo τ₀) :=
          hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
            fun r hr ↦ ⟨hy, hr⟩
        exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).continuousOn.mul
          ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc)).intervalIntegrable_of_Icc
            hτ_lt.le
      · exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).mul_const M).intervalIntegrable
            τ_lo τ₀
      · have hw_nn : 0 ≤ δ⁻¹ * mollC1 ((t - s) / δ) :=
          mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
        have hcv : convexPosApprox ε (f y s) ≤ M :=
          (convexPosApprox_bounds hε).2.trans (max_le (hf_le y hy s hs) hM.le)
        exact mul_le_mul_of_nonneg_left hcv hw_nn
    refine hc_le.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_inv_delta_mollC1_eq_one hδ ht.1 ht.2, one_mul]
  have hv_init_E : ∀ y ∈ E, v y (τ_lo + δ) ≤ η' := fun y hy ↦ by
    have hyR : y ∈ closedBall x₀ R :=
      (hE_sub.trans (ball_subset_ball (by linarith)) |>.trans ball_subset_closedBall) hy
    have hc_le : ∫ s in τ_lo..τ₀,
          δ⁻¹ * mollC1 (((τ_lo + δ) - s) / δ) * convexPosApprox ε (f y s) ≤
        ∫ s in τ_lo..τ₀, (δ⁻¹ * mollC1 (((τ_lo + δ) - s) / δ)) * η' := by
      refine intervalIntegral.integral_mono_on hτ_lt.le ?_ ?_ fun s hs ↦ ?_
      · have hfc : ContinuousOn (fun s ↦ f y s) (Icc τ_lo τ₀) :=
          hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
            fun r hr ↦ ⟨hyR, hr⟩
        exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).continuousOn.mul
          ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc)).intervalIntegrable_of_Icc
            hτ_lt.le
      · exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).mul_const η').intervalIntegrable
            τ_lo τ₀
      · rcases le_or_gt s (τ_lo + δ) with hs_le | hs_gt
        · have hw_nn : 0 ≤ δ⁻¹ * mollC1 (((τ_lo + δ) - s) / δ) :=
            mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
          have hfs : f y s ≤ η' := by
            have hdif := hdiff_le y hyR s hs τ_lo ⟨le_rfl, hτ_lt.le⟩
              (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith)
            linarith [(abs_le.mp hdif).2, hE_nonpos y hy]
          have hcv : convexPosApprox ε (f y s) ≤ η' :=
            (convexPosApprox_bounds hε).2.trans (max_le hfs hη'_pos.le)
          exact mul_le_mul_of_nonneg_left hcv hw_nn
        · have hle0 : ((τ_lo + δ) - s) / δ ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
          simp [mollC1_eq_zero_of_not_mem (Or.inl hle0)]
    refine hc_le.trans_eq ?_
    rw [intervalIntegral.integral_mul_const,
      integral_inv_delta_mollC1_eq_one hδ le_rfl hδ_lt.le, one_mul]
  let W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ M - v y (s / d) + C_sub *
      (s / d - (τ_lo + δ))
  have hmap_t : ∀ {s}, s ∈ Icc (d * (τ_lo + δ)) (d * τ₀) → s / d ∈ Icc (τ_lo + δ) τ₀ :=
    fun hs ↦ ⟨(le_div_iff₀ hd).mpr (by linarith [hs.1]), (div_le_iff₀ hd).mpr (by linarith [hs.2])⟩
  have hW_cont : ContinuousOn (Function.uncurry W)
      (Icc (d * (τ_lo + δ)) (d * τ₀) ×ˢ closedBall x₀ R) := by
    change ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M - Function.uncurry v (p.2, p.1 / d) +
        C_sub * (p.1 / d - (τ_lo + δ)))
      (Icc (d * (τ_lo + δ)) (d * τ₀) ×ˢ closedBall x₀ R)
    have hv_cmp : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Function.uncurry v (p.2, p.1 / d))
        (Icc (d * (τ_lo + δ)) (d * τ₀) ×ˢ closedBall x₀ R) :=
      hv_cont.comp (continuous_snd.prodMk (continuous_fst.div_const d)).continuousOn
        fun p hp ↦ mk_mem_prod hp.2 (hmap_t hp.1)
    exact (continuousOn_const.sub hv_cmp).add
      (continuousOn_const.mul ((continuous_fst.div_const d).sub continuous_const).continuousOn)
  have hW_nn : ∀ s ∈ Icc (d * (τ_lo + δ)) (d * τ₀), ∀ y ∈ closedBall x₀ R, 0 ≤ W s y :=
    fun s hs y hy ↦ by
      have ht_in := hmap_t hs
      have hvm := hv_le_M y hy (s / d) ht_in
      have hc_nn : 0 ≤ C_sub * (s / d - (τ_lo + δ)) := mul_nonneg hC (by linarith [ht_in.1])
      dsimp only [W]; linarith
  have hW_reg : ∀ s ∈ Ioo (d * (τ_lo + δ)) (d * τ₀), ∀ y ∈ ball x₀ R,
      DifferentiableAt ℝ (fun σ ↦ W σ y) s ∧ ContDiffAt ℝ 2 (W s) y ∧
        0 ≤ deriv (fun σ ↦ W σ y) s - Laplacian.laplacian (W s) y := fun s hs y hy ↦ by
    have ht_in : s / d ∈ Ioo (τ_lo + δ) τ₀ :=
      ⟨(lt_div_iff₀ hd).mpr (by linarith [hs.1]), (div_lt_iff₀ hd).mpr (by linarith [hs.2])⟩
    obtain ⟨hdt, hcd, hpde⟩ := hv_reg y hy (s / d) ht_in
    have hsd : HasDerivAt (fun σ : ℝ ↦ σ / d) d⁻¹ s := by
      convert (hasDerivAt_id' s).div_const d using 1; simp [one_div]
    have hvd : HasDerivAt (fun σ ↦ v y (σ / d)) (deriv (v y) (s / d) * d⁻¹) s := by
      change HasDerivAt (v y ∘ fun σ ↦ σ / d) _ s
      exact hdt.hasDerivAt.comp s hsd
    have hW_d : HasDerivAt (fun σ ↦ W σ y) (-(deriv (v y) (s / d) * d⁻¹) + C_sub * d⁻¹) s := by
      have hc := (hsd.sub_const (τ_lo + δ)).const_mul C_sub
      exact (((hasDerivAt_const s M).fun_sub hvd).fun_add hc).congr_deriv (by ring)
    obtain ⟨hW_cd, hW_lap⟩ := laplacian_const_sub (M + C_sub * (s / d - (τ_lo + δ))) hcd
    have hW_eq : W s = fun z ↦ (M + C_sub * (s / d - (τ_lo + δ))) - v z (s / d) :=
      funext fun z ↦ by dsimp only [W]; ring
    rw [← hW_eq] at hW_cd hW_lap
    refine ⟨hW_d.differentiableAt, hW_cd, ?_⟩
    rw [hW_d.deriv, hW_lap]
    have hd_sub : -(deriv (v y) (s / d) * d⁻¹) + C_sub * d⁻¹ -
          (-Laplacian.laplacian (fun z ↦ v z (s / d)) y) =
        d⁻¹ * (C_sub -
          (deriv (v y) (s / d) - d * Laplacian.laplacian (fun z ↦ v z (s / d)) y)) := by
      field_simp [hd.ne']; ring
    rw [hd_sub]
    exact mul_nonneg (inv_nonneg.mpr hd.le) (sub_nonneg.mpr hpde)
  have hW_init : ∀ y ∈ E, M - η' ≤ W (d * (τ_lo + δ)) y := fun y hy ↦ by
    dsimp only [W]
    rw [mul_div_cancel_left₀ _ hd.ne', sub_self, mul_zero, add_zero]
    linarith [hv_init_E y hy]
  have hstep := rescaled_two_step_heat_ball hn hd hR hδ hδ_lt16 (by linarith : 0 < M - η')
    hE_meas hE_sub hE_vol hspan hW_cont hW_nn hW_reg hW_init τ hτ x hx
  have hτ_gt_lo : τ_lo + δ < τ := by linarith [hτ.1, hspan, hδ_lt16]
  have hxR : x ∈ closedBall x₀ R := (closedBall_subset_closedBall (by linarith)) hx
  have hv_low : f x τ - η' - ε / 2 ≤ v x τ := by
    have hc_le : ∫ s in τ_lo..τ₀, (δ⁻¹ * mollC1 ((τ - s) / δ)) * (f x τ - η' - ε / 2) ≤
        v x τ := by
      refine intervalIntegral.integral_mono_on hτ_lt.le ?_ ?_ fun s hs ↦ ?_
      · exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).mul_const _).intervalIntegrable
            τ_lo τ₀
      · have hfc : ContinuousOn (fun s ↦ f x s) (Icc τ_lo τ₀) :=
          hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
            fun r hr ↦ ⟨hxR, hr⟩
        exact ((continuous_const.mul (continuous_mollC1.comp
          ((continuous_const.sub continuous_id).div_const δ))).continuousOn.mul
          ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc)).intervalIntegrable_of_Icc
            hτ_lt.le
      · rcases le_or_gt s (τ - δ) with hs_lo | hs_gt_lo
        · have hge1 : 1 ≤ (τ - s) / δ := by rw [le_div_iff₀ hδ]; linarith
          simp [mollC1_eq_zero_of_not_mem (Or.inr hge1)]
        · rcases le_or_gt s τ with hs_le_τ | hs_gt_τ
          · have hw_nn : 0 ≤ δ⁻¹ * mollC1 ((τ - s) / δ) :=
              mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
            have hfs : f x τ - η' ≤ f x s := by
              have hdif := hdiff_le x hxR τ ⟨by linarith, hτ.2.le⟩ s hs
                (by rw [abs_of_nonneg (by linarith)]; linarith)
              linarith [(abs_le.mp hdif).2]
            have hcv : f x τ - η' - ε / 2 ≤ convexPosApprox ε (f x s) :=
              le_trans (by linarith [le_max_left (f x s) 0]) (convexPosApprox_bounds hε).1
            exact mul_le_mul_of_nonneg_left hcv hw_nn
          · have hle0 : (τ - s) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
            simp [mollC1_eq_zero_of_not_mem (Or.inl hle0)]
    rw [intervalIntegral.integral_mul_const,
      integral_inv_delta_mollC1_eq_one hδ hτ_gt_lo.le hτ.2.le, one_mul] at hc_le
    exact hc_le
  have hW_τ : W (d * τ) x = M - v x τ + C_sub * (τ - (τ_lo + δ)) := by
    dsimp only [W]; rw [mul_div_cancel_left₀ _ hd.ne']
  rw [hW_τ] at hstep
  have hτ_span : C_sub * (τ - (τ_lo + δ)) ≤ C_sub * S_R :=
    mul_le_mul_of_nonneg_left (by linarith [hτ.2, hspan]) hC
  have hθη : parabTheta n * η' ≤ η' :=
    mul_le_of_le_one_left hη'_pos.le (parabTheta_le_one hn)
  have hexpand1 : parabTheta n * (M - η') = parabTheta n * M - parabTheta n * η' := by ring
  have hexpand2 : (1 - parabTheta n) * M = M - parabTheta n * M := by ring
  rw [hexpand1] at hstep
  rw [hexpand2]
  have hε_eq : ε = ξ / 2 := rfl
  linarith [hη'_le_ξ, hε_eq]

/-- Scale-invariant parabolic density-drop lemma on `Q_R^-` (`V8.tex` Prop. 7.4 / Sec. 7.2). -/
theorem parabolic_posPart_density_drop {n : ℕ} (hn : 0 < n)
    {d R C_sub M τ_lo τ₀ : ℝ} (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C_sub) (hM : 0 ≤ M)
    (hspan : τ₀ - τ_lo = parabAspect n d * R ^ 2) {x₀ : EuclideanSpace ℝ (Fin n)}
        {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
    (hf_le : ∀ y ∈ closedBall x₀ R, ∀ τ ∈ Icc τ_lo τ₀, f y τ ≤ M)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ ball x₀ (R / 32))
    (hE_vol : volume (ball x₀ (R / 32)) ≤ 2 * volume E) (hE_nonpos : ∀ y ∈ E, f y τ_lo ≤ 0) :
    ∀ x ∈ closedBall x₀ (R / 4), ∀ τ ∈ Icc (τ₀ - parabAspect n d * R ^ 2 / 8) τ₀,
      f x τ ≤ (1 - parabTheta n) * M + C_sub * (parabAspect n d * R ^ 2) := by
  set S_R : ℝ := parabAspect n d * R ^ 2
  have hS_pos : 0 < S_R := mul_pos (parabAspect_pos hn hd) (sq_pos_of_pos hR)
  rcases hM.eq_or_lt with rfl | hM_pos
  · intro x hx τ hτ
    have hxR : x ∈ closedBall x₀ R := (closedBall_subset_closedBall (by linarith)) hx
    have hτ_icc : τ ∈ Icc τ_lo τ₀ := ⟨by linarith [hτ.1, hspan], hτ.2⟩
    have hcs : 0 ≤ C_sub * S_R := mul_nonneg hC hS_pos.le
    linarith [hf_le x hxR τ hτ_icc]
  · intro x hx τ hτ
    have hIoo := parabolic_posPart_density_drop_Ioo hn hd hR hC hM_pos hspan hf hf_le
      hE_meas hE_sub hE_vol hE_nonpos x hx
    have hxR : x ∈ closedBall x₀ R := (closedBall_subset_closedBall (by linarith)) hx
    have hfc : ContinuousOn (f x) (Icc τ_lo τ₀) :=
      hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
        fun r hr ↦ ⟨hxR, hr⟩
    have hsub_τ : Icc (τ₀ - S_R / 8) τ₀ ⊆ Icc τ_lo τ₀ := fun r hr ↦
      ⟨by linarith [hr.1, hspan], hr.2⟩
    have hfc' : ContinuousOn (f x) (Icc (τ₀ - S_R / 8) τ₀) := hfc.mono hsub_τ
    have hcl : τ ∈ closure (Ioo (τ₀ - S_R / 8) τ₀) := by
      rw [closure_Ioo (by linarith : τ₀ - S_R / 8 ≠ τ₀)]
      exact hτ
    have hne : (𝓝[Ioo (τ₀ - S_R / 8) τ₀] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend : Tendsto (f x) (𝓝[Ioo (τ₀ - S_R / 8) τ₀] τ) (𝓝 (f x τ)) :=
      ((hfc' τ hτ).tendsto).mono_left (nhdsWithin_mono τ Ioo_subset_Icc_self)
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hIoo)

/-- Uniform-radius pair iteration (`V8.tex` Prop. 7.4 / Cor. 7.5): if `min f₁ f₂ ≤ 0` and both
solve `∂_τ f_i - d Δ f_i ≤ C_sub` on positivity sets, there is a uniform `r > 0` such that on
each `Q_r^-(x₀, τ₀)` one of `f₁, f₂` is bounded above by `η`. -/
theorem uniform_radius_pair_bound {n : ℕ} (hn : 0 < n) {d R₀ C_sub M₀ η : ℝ}
    (hd : 0 < d) (hR₀ : 0 < R₀) (hC : 0 ≤ C_sub) (hM₀ : 0 ≤ M₀) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        PiecewiseParabolicSubsol n d C_sub x₀ R₀ (τ₀ - parabAspect n d * R₀ ^ 2) τ₀ f₁ →
        PiecewiseParabolicSubsol n d C_sub x₀ R₀ (τ₀ - parabAspect n d * R₀ ^ 2) τ₀ f₂ →
        (∀ y ∈ closedBall x₀ R₀, ∀ τ ∈ Icc (τ₀ - parabAspect n d * R₀ ^ 2) τ₀,
          f₁ y τ ≤ M₀ ∧ f₂ y τ ≤ M₀ ∧ min (f₁ y τ) (f₂ y τ) ≤ 0) →
        ((∀ x ∈ closedBall x₀ r, ∀ τ ∈ Icc (τ₀ - parabAspect n d * r ^ 2) τ₀, f₁ x τ ≤ η) ∨
         (∀ x ∈ closedBall x₀ r, ∀ τ ∈ Icc (τ₀ - parabAspect n d * r ^ 2) τ₀, f₂ x τ ≤ η)) := by
  set θ : ℝ := parabTheta n
  have hθ_pos : 0 < θ := parabTheta_pos hn
  have hθ_le : θ ≤ 1 := parabTheta_le_one hn
  have hpa_pos : 0 < parabAspect n d := parabAspect_pos hn hd
  set R₁ : ℝ := min R₀ (Real.sqrt (θ * η / (4 * (C_sub + 1) * parabAspect n d)))
  have hR₁_pos : 0 < R₁ := lt_min hR₀ (Real.sqrt_pos.mpr (by positivity))
  have hR₁_le : R₁ ≤ R₀ := min_le_left _ _
  have hR₁_cs : C_sub * (parabAspect n d * R₁ ^ 2) ≤ θ * η / 4 := by
    have hsq : R₁ ^ 2 ≤ θ * η / (4 * (C_sub + 1) * parabAspect n d) := by
      have h1 : R₁ ≤ Real.sqrt (θ * η / (4 * (C_sub + 1) * parabAspect n d)) := min_le_right _ _
      have h2 : R₁ ^ 2 ≤ (Real.sqrt (θ * η / (4 * (C_sub + 1) * parabAspect n d))) ^ 2 :=
        sq_le_sq' (by linarith) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    calc C_sub * (parabAspect n d * R₁ ^ 2)
        ≤ (C_sub + 1) * (parabAspect n d * (θ * η / (4 * (C_sub + 1) * parabAspect n d))) := by
          gcongr; linarith
      _ = θ * η / 4 := by
          have hC1 : C_sub + 1 ≠ 0 := by linarith
          field_simp [hpa_pos.ne', hC1]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - θ) ^ N * M₀ ≤ η / 4 := by
    by_cases hθ1 : θ = 1
    · refine ⟨1, ?_⟩
      rw [hθ1, sub_self, pow_one, zero_mul]
      positivity
    · have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ_le hθ1)
      have h1θ_lt : 1 - θ < 1 := by linarith
      rcases hM₀.eq_or_lt with rfl | hM₀_pos
      · refine ⟨1, ?_⟩
        rw [mul_zero]
        linarith
      · obtain ⟨N, hN'⟩ :=
          exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < η / 4) hM₀_pos) h1θ_lt
        exact ⟨N, ((lt_div_iff₀ hM₀_pos).mp hN').le⟩
  refine ⟨R₁ / (4 : ℝ) ^ (2 * N), by positivity, ?_, ?_⟩
  · have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * N) := one_le_pow₀ (by norm_num)
    exact (div_le_self hR₁_pos.le hpow).trans hR₁_le
  · intro x₀ τ₀ f₁ f₂ hf₁ hf₂ hdata
    have hind : ∀ k : ℕ, k ≤ 2 * N →
        ∃ c₁ c₂ : ℕ, c₁ + c₂ = k ∧
          (∀ x ∈ closedBall x₀ (R₁ / 4 ^ k),
            ∀ τ ∈ Icc (τ₀ - parabAspect n d * (R₁ / 4 ^ k) ^ 2) τ₀,
              f₁ x τ ≤ (1 - θ) ^ c₁ * M₀ + η / 4) ∧
          (∀ x ∈ closedBall x₀ (R₁ / 4 ^ k),
            ∀ τ ∈ Icc (τ₀ - parabAspect n d * (R₁ / 4 ^ k) ^ 2) τ₀,
              f₂ x τ ≤ (1 - θ) ^ c₂ * M₀ + η / 4) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨0, 0, rfl, ?_, ?_⟩
        · intro x hx τ hτ
          have hpow1 : R₁ / (4 : ℝ) ^ 0 = R₁ := by simp
          rw [hpow1] at hx hτ
          have hx₀ : x ∈ closedBall x₀ R₀ := closedBall_subset_closedBall hR₁_le hx
          have hτ₀ : τ ∈ Icc (τ₀ - parabAspect n d * R₀ ^ 2) τ₀ :=
            ⟨by nlinarith [hτ.1, hpa_pos, sq_le_sq' (by linarith) hR₁_le], hτ.2⟩
          linarith [(hdata x hx₀ τ hτ₀).1]
        · intro x hx τ hτ
          have hpow1 : R₁ / (4 : ℝ) ^ 0 = R₁ := by simp
          rw [hpow1] at hx hτ
          have hx₀ : x ∈ closedBall x₀ R₀ := closedBall_subset_closedBall hR₁_le hx
          have hτ₀ : τ ∈ Icc (τ₀ - parabAspect n d * R₀ ^ 2) τ₀ :=
            ⟨by nlinarith [hτ.1, hpa_pos, sq_le_sq' (by linarith) hR₁_le], hτ.2⟩
          linarith [(hdata x hx₀ τ hτ₀).2.1]
      | succ k ih =>
        obtain ⟨c₁, c₂, hc_sum, hf₁_bd, hf₂_bd⟩ := ih (Nat.le_of_succ_le hk)
        set R_k : ℝ := R₁ / (4 : ℝ) ^ k
        set R_next : ℝ := R₁ / (4 : ℝ) ^ (k + 1)
        have hR_next_eq : R_next = R_k / 4 := by
          dsimp only [R_next, R_k]; rw [pow_succ]; ring
        have hR_k_pos : 0 < R_k := by positivity
        have hR_k_le1 : R_k ≤ R₁ := div_le_self hR₁_pos.le (one_le_pow₀ (by norm_num))
        have hR_k_le0 : R_k ≤ R₀ := hR_k_le1.trans hR₁_le
        set τ_k : ℝ := τ₀ - parabAspect n d * R_k ^ 2
        have hτ_k_ge : τ₀ - parabAspect n d * R₀ ^ 2 ≤ τ_k := by
          dsimp only [τ_k]
          nlinarith [hpa_pos, sq_le_sq' (by linarith) hR_k_le0]
        have hf₁_k : PiecewiseParabolicSubsol n d C_sub x₀ R_k τ_k τ₀ f₁ :=
          piecewiseParabolicSubsolMono hR_k_le0 hτ_k_ge hf₁
        have hf₂_k : PiecewiseParabolicSubsol n d C_sub x₀ R_k τ_k τ₀ f₂ :=
          piecewiseParabolicSubsolMono hR_k_le0 hτ_k_ge hf₂
        have hcs_k : C_sub * (parabAspect n d * R_k ^ 2) ≤ θ * η / 4 :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hR_k_le1) hpa_pos.le) hC).trans
            hR₁_cs
        have hS_next_le : parabAspect n d * R_next ^ 2 ≤ parabAspect n d * R_k ^ 2 / 8 := by
          rw [hR_next_eq]
          nlinarith [hpa_pos, sq_nonneg R_k]
        have hsub_next_ball : closedBall x₀ R_next ⊆ closedBall x₀ R_k := by
          rw [hR_next_eq]; exact closedBall_subset_closedBall (by linarith)
        have hsub_next_t : Icc (τ₀ - parabAspect n d * R_next ^ 2) τ₀ ⊆
            Icc (τ₀ - parabAspect n d * R_k ^ 2 / 8) τ₀ := fun τ hτ ↦
          ⟨by linarith [hτ.1], hτ.2⟩
        have hsub_k_t : Icc (τ₀ - parabAspect n d * R_k ^ 2 / 8) τ₀ ⊆ Icc τ_k τ₀ := fun τ hτ ↦
          ⟨by dsimp only [τ_k]; nlinarith [hτ.1, hpa_pos, sq_nonneg R_k], hτ.2⟩
        let E₁ : Set (EuclideanSpace ℝ (Fin n)) :=
            ball x₀ (R_k / 32) ∩ {y ∈ closedBall x₀ R₀ | f₁ y τ_k ≤ 0}
        let E₂ : Set (EuclideanSpace ℝ (Fin n)) :=
            ball x₀ (R_k / 32) ∩ {y ∈ closedBall x₀ R₀ | f₂ y τ_k ≤ 0}
        have hτ_k_in0 : τ_k ∈ Icc (τ₀ - parabAspect n d * R₀ ^ 2) τ₀ :=
          ⟨hτ_k_ge, by dsimp only [τ_k]; nlinarith [hpa_pos, sq_nonneg R_k]⟩
        have hE₁_meas : MeasurableSet E₁ := by
          have hc : ContinuousOn (fun y ↦ f₁ y τ_k) (closedBall x₀ R₀) :=
            hf₁.hcont.comp ((continuousOn_id (s := closedBall x₀ R₀)).prodMk continuousOn_const)
              fun y hy ↦ ⟨hy, hτ_k_in0⟩
          exact measurableSet_ball.inter
            (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic).measurableSet
        have hE₂_meas : MeasurableSet E₂ := by
          have hc : ContinuousOn (fun y ↦ f₂ y τ_k) (closedBall x₀ R₀) :=
            hf₂.hcont.comp ((continuousOn_id (s := closedBall x₀ R₀)).prodMk continuousOn_const)
              fun y hy ↦ ⟨hy, hτ_k_in0⟩
          exact measurableSet_ball.inter
            (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic).measurableSet
        have hcov : ball x₀ (R_k / 32) ⊆ E₁ ∪ E₂ := fun y hy ↦ by
          have hyR₀ : y ∈ closedBall x₀ R₀ :=
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hy
          have hmin := (hdata y hyR₀ τ_k hτ_k_in0).2.2
          rcases min_le_iff.mp hmin with h1 | h2
          · exact Or.inl ⟨hy, hyR₀, h1⟩
          · exact Or.inr ⟨hy, hyR₀, h2⟩
        have hsum_vol : volume (ball x₀ (R_k / 32)) ≤ volume E₁ + volume E₂ :=
          (measure_mono hcov).trans (measure_union_le E₁ E₂)
        have hM₁_nn : 0 ≤ (1 - θ) ^ c₁ * M₀ + η / 4 :=
          add_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hθ_le) _) hM₀) (by positivity)
        have hM₂_nn : 0 ≤ (1 - θ) ^ c₂ * M₀ + η / 4 :=
          add_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hθ_le) _) hM₀) (by positivity)
        rcases le_total (volume E₁) (volume E₂) with hvol12 | hvol21
        · have hvol2 : volume (ball x₀ (R_k / 32)) ≤ 2 * volume E₂ := by
            rw [two_mul]; exact hsum_vol.trans (add_le_add hvol12 le_rfl)
          have hdrop := parabolic_posPart_density_drop hn hd hR_k_pos hC hM₂_nn
            (by dsimp only [τ_k]; ring) hf₂_k hf₂_bd hE₂_meas inter_subset_left hvol2
            (fun _ hy ↦ hy.2.2)
          refine ⟨c₁, c₂ + 1, by omega, ?_, ?_⟩
          · intro x hx τ hτ
            exact hf₁_bd x (hsub_next_ball hx) τ (hsub_k_t (hsub_next_t hτ))
          · intro x hx τ hτ
            rw [hR_next_eq] at hx
            have hle := hdrop x hx τ (hsub_next_t hτ)
            have hcalc : (1 - θ) * ((1 - θ) ^ c₂ * M₀ + η / 4) +
                  C_sub * (parabAspect n d * R_k ^ 2) ≤
                (1 - θ) ^ (c₂ + 1) * M₀ + η / 4 := by
              calc (1 - θ) * ((1 - θ) ^ c₂ * M₀ + η / 4) +
                    C_sub * (parabAspect n d * R_k ^ 2)
                  = (1 - θ) ^ (c₂ + 1) * M₀ + (1 - θ) * (η / 4) +
                      C_sub * (parabAspect n d * R_k ^ 2) := by
                    rw [pow_succ']; ring
                _ ≤ (1 - θ) ^ (c₂ + 1) * M₀ + (1 - θ) * (η / 4) + θ * η / 4 := by
                    linarith [hcs_k]
                _ = (1 - θ) ^ (c₂ + 1) * M₀ + η / 4 := by ring
            exact hle.trans hcalc
        · have hvol1 : volume (ball x₀ (R_k / 32)) ≤ 2 * volume E₁ := by
            rw [two_mul]; exact hsum_vol.trans (add_le_add le_rfl hvol21)
          have hdrop := parabolic_posPart_density_drop hn hd hR_k_pos hC hM₁_nn
            (by dsimp only [τ_k]; ring) hf₁_k hf₁_bd hE₁_meas inter_subset_left hvol1
            (fun _ hy ↦ hy.2.2)
          refine ⟨c₁ + 1, c₂, by omega, ?_, ?_⟩
          · intro x hx τ hτ
            rw [hR_next_eq] at hx
            have hle := hdrop x hx τ (hsub_next_t hτ)
            have hcalc : (1 - θ) * ((1 - θ) ^ c₁ * M₀ + η / 4) +
                  C_sub * (parabAspect n d * R_k ^ 2) ≤
                (1 - θ) ^ (c₁ + 1) * M₀ + η / 4 := by
              calc (1 - θ) * ((1 - θ) ^ c₁ * M₀ + η / 4) +
                    C_sub * (parabAspect n d * R_k ^ 2)
                  = (1 - θ) ^ (c₁ + 1) * M₀ + (1 - θ) * (η / 4) +
                      C_sub * (parabAspect n d * R_k ^ 2) := by
                    rw [pow_succ']; ring
                _ ≤ (1 - θ) ^ (c₁ + 1) * M₀ + (1 - θ) * (η / 4) + θ * η / 4 := by
                    linarith [hcs_k]
                _ = (1 - θ) ^ (c₁ + 1) * M₀ + η / 4 := by ring
            exact hle.trans hcalc
          · intro x hx τ hτ
            exact hf₂_bd x (hsub_next_ball hx) τ (hsub_k_t (hsub_next_t hτ))
    obtain ⟨c₁, c₂, hsum, hf₁_fin, hf₂_fin⟩ := hind (2 * N) le_rfl
    have hpow_le : ∀ c : ℕ, N ≤ c → (1 - θ) ^ c * M₀ + η / 4 ≤ η := fun c hc ↦ by
      have hp : (1 - θ) ^ c ≤ (1 - θ) ^ N :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hθ_le) (by linarith) hc
      have hm : (1 - θ) ^ c * M₀ ≤ (1 - θ) ^ N * M₀ := mul_le_mul_of_nonneg_right hp hM₀
      linarith [hN, hη]
    have hsplit : N ≤ c₁ ∨ N ≤ c₂ := by omega
    rcases hsplit with hc₁ | hc₂
    · exact Or.inl fun x hx τ hτ ↦ (hf₁_fin x hx τ hτ).trans (hpow_le c₁ hc₁)
    · exact Or.inr fun x hx τ hτ ↦ (hf₂_fin x hx τ hτ).trans (hpow_le c₂ hc₂)



end PDEBase.Parabolic.LocalSubsolutionEstimates

end
