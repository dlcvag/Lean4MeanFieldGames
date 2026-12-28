/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.CenteredCube
import PDEBase.Parabolic.LocalSubsolutionEstimates.TestFunction

/-!
# Localized parabolic mean-value inequality

For nonnegative piecewise `C^{2,1}` subsolutions `∂ₜ w - d Δ w ≤ 0` of the heat equation on the
cylinder `closedBall x₀ r × [t₀ - ρ, t₀]`, with an optional downward jump in time at `t_s`,
the value `w(x₀, t₀)` is bounded by a constant times the integral of `w` over the cylinder.

## Main declarations

* `PDEBase.Parabolic.LocalSubsolutionEstimates.ParabolicSubsolPiece`: a piecewise subsolution.
* `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_mean_value_ineq`: the inequality.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Piecewise `C^{2,1}` parabolic subsolution `∂_t w - d Δ w ≤ 0`
on `closedBall x₀ r × [t_a, t_b]`. -/
structure ParabolicSubsolPiece (n : ℕ) (d : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (r t_a t_b : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) where
  /-- Time derivative function on the parabolic cylinder piece. -/
  wt : EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  hcont : ContinuousOn (Function.uncurry w) (closedBall x₀ r ×ˢ Icc t_a t_b)
  hnonneg : ∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc t_a t_b, 0 ≤ w y t
  hcd2 : ∀ t ∈ Icc t_a t_b, ContDiffOn ℝ 2 (fun y ↦ w y t) (ball x₀ r)
  hcont_wt : ContinuousOn (Function.uncurry wt) (closedBall x₀ r ×ˢ Icc t_a t_b)
  hderiv : ∀ y ∈ closedBall x₀ r, ∀ t ∈ Ioo t_a t_b, HasDerivAt (w y) (wt y t) t
  hsub : ∀ y ∈ ball x₀ r, ∀ t ∈ Ioo t_a t_b,
    wt y t - d * Laplacian.laplacian (fun z ↦ w z t) y ≤ 0

lemma continuousOn_setIntegral_compact {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_cp : IsCompact Q)
    (hQ_meas : MeasurableSet Q) {t_a t_b : ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Q ×ˢ Icc t_a t_b)) :
    ContinuousOn (fun t ↦ ∫ y in Q, G y t) (Icc t_a t_b) := by
  rcases lt_or_ge t_b t_a with hlt | hle
  · simp [Icc_eq_empty_of_lt hlt]
  obtain ⟨B, hB⟩ := (hQ_cp.prod isCompact_Icc).bddAbove_image hG.norm
  have _ : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ_cp.measure_lt_top⟩
  intro t₀ ht₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
    (integrable_const B) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hc : ContinuousOn (fun y ↦ G y t) Q :=
      hG.comp ((continuousOn_id (s := Q)).prodMk continuousOn_const) fun y hy ↦ mk_mem_prod hy ht
    exact hc.aestronglyMeasurable hQ_meas
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem hQ_meas] with y hy
    exact hB ⟨(y, t), mk_mem_prod hy ht, rfl⟩
  · filter_upwards [ae_restrict_mem hQ_meas] with y hy
    exact (hG.comp ((continuousOn_const (s := Icc t_a t_b)).prodMk continuousOn_id)
      fun t ht ↦ mk_mem_prod hy ht) t₀ ht₀

lemma piece_energy_ineq {n : ℕ} (hn : 0 < n) {d r ρ_t t₀ ε C_mv t_a t_b : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hε : 0 < ε) (hC : 0 < C_mv)
    {x₀ : EuclideanSpace ℝ (Fin n)} (ht_ab : t_a ≤ t_b) (ht_a : t₀ - ρ_t ≤ t_a) (ht_b : t_b ≤ t₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hw : ParabolicSubsolPiece n d x₀ r t_a t_b w)
    (hpsi_bd : ∀ y : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (t₀ - ρ_t) t₀,
      mvTestFuncDt d t₀ ρ_t ε x₀ (r / (2 * Real.sqrt n)) y t +
        d * Laplacian.laplacian
          (fun z ↦ mvTestFunc d t₀ ρ_t ε x₀ (r / (2 * Real.sqrt n)) z t) y ≤ C_mv) :
    (∫ y in centeredCube n x₀ (r / (2 * Real.sqrt n)),
        w y t_b * mvTestFunc d t₀ ρ_t ε x₀ (r / (2 * Real.sqrt n)) y t_b) -
      (∫ y in centeredCube n x₀ (r / (2 * Real.sqrt n)),
        w y t_a * mvTestFunc d t₀ ρ_t ε x₀ (r / (2 * Real.sqrt n)) y t_a) ≤
      C_mv * ∫ s in t_a..t_b, ∫ y in closedBall x₀ r, w y s := by
  set L : ℝ := r / (2 * Real.sqrt n)
  have hL : 0 < L := div_pos hr (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  set Q : Set (EuclideanSpace ℝ (Fin n)) := centeredCube n x₀ L
  have hQ_sub : Q ⊆ ball x₀ r := centeredCube_subset_ball hn hr x₀
  have hQ_cb : Q ⊆ closedBall x₀ r := hQ_sub.trans ball_subset_closedBall
  have hQ_cp : IsCompact Q := isCompact_centeredCube x₀ L
  have hQ_meas : MeasurableSet Q := measurableSet_centeredCube x₀ L
  let ψ := mvTestFunc d t₀ ρ_t ε x₀ L
  let ψ_t := mvTestFuncDt d t₀ ρ_t ε x₀ L
  let I : ℝ → ℝ := fun t ↦ ∫ y in Q, w y t * ψ y t
  let I' : ℝ → ℝ := fun t ↦ ∫ y in Q, (hw.wt y t * ψ y t + w y t * ψ_t y t)
  have hψ_cont : ContinuousOn (Function.uncurry ψ) (Q ×ˢ Icc t_a t_b) :=
    (continuousOn_mvTestFunc hd hε x₀ L ht_b).mono (prod_mono (subset_univ _) Subset.rfl)
  have hψt_cont : ContinuousOn (Function.uncurry ψ_t) (Q ×ˢ Icc t_a t_b) :=
    (continuousOn_mvTestFuncDt hd hε x₀ L ht_b).mono (prod_mono (subset_univ _) Subset.rfl)
  have hG_cont : ContinuousOn (Function.uncurry fun y t ↦ w y t * ψ y t) (Q ×ˢ Icc t_a t_b) :=
    (hw.hcont.mono (prod_mono hQ_cb Subset.rfl)).mul hψ_cont
  have hG'_cont : ContinuousOn
      (Function.uncurry fun y t ↦ hw.wt y t * ψ y t + w y t * ψ_t y t) (Q ×ˢ Icc t_a t_b) :=
    ((hw.hcont_wt.mono (prod_mono hQ_cb Subset.rfl)).mul hψ_cont).add
      ((hw.hcont.mono (prod_mono hQ_cb Subset.rfl)).mul hψt_cont)
  have hI_cont : ContinuousOn I (Icc t_a t_b) :=
    continuousOn_setIntegral_compact hQ_cp hQ_meas hG_cont
  have hI'_cont : ContinuousOn I' (Icc t_a t_b) :=
    continuousOn_setIntegral_compact hQ_cp hQ_meas hG'_cont
  have hI_deriv : ∀ t ∈ Ioo t_a t_b, HasDerivAt I (I' t) t := fun t ht ↦ by
    set δ : ℝ := min (t - t_a) (t_b - t) / 2
    have hdt1 : 0 < t - t_a := sub_pos.mpr ht.1
    have hdt2 : 0 < t_b - t := sub_pos.mpr ht.2
    have hδ : 0 < δ := by positivity
    have hs : Ioo (t - δ) (t + δ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hsub_t : Icc (t - δ) (t + δ) ⊆ Ioo t_a t_b := fun s hs' ↦
      ⟨by linarith [show δ = min (t - t_a) (t_b - t) / 2 from rfl,
          hs'.1, min_le_left (t - t_a) (t_b - t)],
       by linarith [show δ = min (t - t_a) (t_b - t) / 2 from rfl,
          hs'.2, min_le_right (t - t_a) (t_b - t)]⟩
    obtain ⟨B, hB⟩ := (hQ_cp.prod (isCompact_Icc (a := t - δ) (b := t + δ))).bddAbove_image
      (hG'_cont.mono (prod_mono Subset.rfl (hsub_t.trans Ioo_subset_Icc_self))).norm
    have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun y ↦ w y s * ψ y s) (volume.restrict Q) := by
      filter_upwards [mem_nhds_iff.mpr ⟨Ioo (t - δ) (t + δ), Subset.rfl, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩] with s hs'
      have hc : ContinuousOn (fun y ↦ w y s * ψ y s) Q :=
        hG_cont.comp ((continuousOn_id (s := Q)).prodMk continuousOn_const)
          fun y hy ↦ mk_mem_prod hy (Ioo_subset_Icc_self (hsub_t (Ioo_subset_Icc_self hs')))
      exact hc.aestronglyMeasurable hQ_meas
    have hint0 : Integrable (fun y ↦ w y t * ψ y t) (volume.restrict Q) :=
      (hG_cont.comp ((continuousOn_id (s := Q)).prodMk continuousOn_const)
        fun y hy ↦ mk_mem_prod hy (Ioo_subset_Icc_self ht)).integrableOn_compact hQ_cp
    have hmeas' : AEStronglyMeasurable
        (fun y ↦ hw.wt y t * ψ y t + w y t * ψ_t y t) (volume.restrict Q) :=
      (hG'_cont.comp ((continuousOn_id (s := Q)).prodMk continuousOn_const)
        fun y hy ↦ mk_mem_prod hy (Ioo_subset_Icc_self ht)).aestronglyMeasurable hQ_meas
    have hbd' : ∀ᵐ y ∂(volume.restrict Q), ∀ s ∈ Ioo (t - δ) (t + δ),
        ‖hw.wt y s * ψ y s + w y s * ψ_t y s‖ ≤ B := by
      filter_upwards [ae_restrict_mem hQ_meas] with y hy s hs'
      exact hB ⟨(y, s), mk_mem_prod hy (Ioo_subset_Icc_self hs'), rfl⟩
    have hdiff : ∀ᵐ y ∂(volume.restrict Q), ∀ s ∈ Ioo (t - δ) (t + δ),
        HasDerivAt (fun τ ↦ w y τ * ψ y τ) (hw.wt y s * ψ y s + w y s * ψ_t y s) s := by
      filter_upwards [ae_restrict_mem hQ_meas] with y hy s hs'
      have hs_in := hsub_t (Ioo_subset_Icc_self hs')
      exact (hw.hderiv y (hQ_cb hy) s hs_in).mul
        (hasDerivAt_mvTestFunc hd hε x₀ L y (hs_in.2.le.trans ht_b))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint0 hmeas' hbd'
      (integrableOn_const hQ_cp.measure_lt_top.ne) hdiff).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_ab hI_cont hI_deriv
    (hI'_cont.intervalIntegrable_of_Icc ht_ab)
  rw [← hftc]
  rcases ht_ab.eq_or_lt with rfl | ht_lt
  · simp
  have hrhs_cont : ContinuousOn (fun s ↦ ∫ y in closedBall x₀ r, w y s) (Icc t_a t_b) :=
    continuousOn_setIntegral_compact (isCompact_closedBall x₀ r) measurableSet_closedBall hw.hcont
  have hI'_int : IntegrableOn I' (Ioo t_a t_b) volume :=
    (hI'_cont.intervalIntegrable_of_Icc ht_ab).1.mono_set Ioo_subset_Ioc_self
  have hrhs_int : IntegrableOn (fun s ↦ C_mv * ∫ y in closedBall x₀ r, w y s)
      (Ioo t_a t_b) volume :=
    ((continuousOn_const.mul hrhs_cont).intervalIntegrable_of_Icc ht_ab).1.mono_set
      Ioo_subset_Ioc_self
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht_ab,
    intervalIntegral.integral_of_le ht_ab,
    ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine setIntegral_mono_on hI'_int hrhs_int measurableSet_Ioo fun s hs ↦ ?_
  have hs_icc : s ∈ Icc t_a t_b := Ioo_subset_Icc_self hs
  have hs_win : s ∈ Icc (t₀ - ρ_t) t₀ := ⟨ht_a.trans hs_icc.1, hs_icc.2.trans ht_b⟩
  have hψ_cd_s : ContDiff ℝ 2 (fun z ↦ ψ z s) :=
    ((contDiff_spatialCutoff x₀ L).mul contDiff_const).mul (contDiff_mvKernel d t₀ ε x₀ s)
  have hψ_supp : ∀ y, (∃ i : Fin n, (3 / 4 : ℝ) * L ≤ |y i - x₀ i|) → ψ y s = 0 := fun y hy ↦ by
    dsimp only [ψ, mvTestFunc]
    rw [spatialCutoff_zero_outer hL hy, zero_mul, zero_mul]
  have hgreen := integral_green_centeredCube hn hL x₀ hQ_sub (hw.hcd2 s hs_icc) hψ_cd_s hψ_supp
  have hw_cb_cont : ContinuousOn (fun y ↦ w y s) (closedBall x₀ r) :=
    hw.hcont.comp ((continuousOn_id (s := closedBall x₀ r)).prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy hs_icc
  have hw_cb_int : IntegrableOn (fun y ↦ w y s) (closedBall x₀ r) :=
    hw_cb_cont.integrableOn_compact (isCompact_closedBall x₀ r)
  have hw_Q_int : IntegrableOn (fun y ↦ w y s) Q := hw_cb_int.mono_set hQ_cb
  have hL_int : IntegrableOn (fun y ↦ hw.wt y s * ψ y s + w y s * ψ_t y s) Q :=
    (hG'_cont.comp ((continuousOn_id (s := Q)).prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy hs_icc).integrableOn_compact hQ_cp
  have hgreen_cont : ContinuousOn
      (fun y ↦ ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
        w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) Q := by
    have h1 := hψ_cd_s.continuous.continuousOn.mul
      ((continuousOn_laplacian isOpen_ball (hw.hcd2 s hs_icc)).mono hQ_sub)
    have h2 := (hw_cb_cont.mono hQ_cb).mul
      ((continuousOn_laplacian isOpen_univ hψ_cd_s.contDiffOn).mono (subset_univ _))
    exact h1.sub h2
  have hgreen_int : IntegrableOn
      (fun y ↦ ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
        w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) Q :=
    hgreen_cont.integrableOn_compact hQ_cp
  have hpt : ∀ y ∈ Q, hw.wt y s * ψ y s + w y s * ψ_t y s ≤
      C_mv * w y s + d * (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
        w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) := fun y hy ↦ by
    have hψ_nn : 0 ≤ ψ y s :=
      mul_nonneg (mul_nonneg (spatialCutoff_bounds x₀ L y).1 (timeCutoff_bounds t₀ ρ_t s).1)
        (hk_pos (mul_pos hd (by linarith [hs_win.2])) _).le
    have hw_nn : 0 ≤ w y s := hw.hnonneg y (hQ_cb hy) s hs_icc
    have hw_sub : hw.wt y s ≤ d * Laplacian.laplacian (fun z ↦ w z s) y := by
      linarith [hw.hsub y (hQ_sub hy) s hs]
    have hbd := hpsi_bd y s hs_win
    calc hw.wt y s * ψ y s + w y s * ψ_t y s
        ≤ (d * Laplacian.laplacian (fun z ↦ w z s) y) * ψ y s + w y s * ψ_t y s := by
          linarith [mul_le_mul_of_nonneg_right hw_sub hψ_nn]
      _ = w y s * (ψ_t y s + d * Laplacian.laplacian (fun z ↦ ψ z s) y) +
            d * (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
              w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) := by ring
      _ ≤ w y s * C_mv + d * (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
            w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) := by
          linarith [mul_le_mul_of_nonneg_left hbd hw_nn]
      _ = C_mv * w y s + d * (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
            w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) := by ring
  calc I' s = ∫ y in Q, (hw.wt y s * ψ y s + w y s * ψ_t y s) := rfl
    _ ≤ ∫ y in Q, (C_mv * w y s + d * (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
          w y s * Laplacian.laplacian (fun z ↦ ψ z s) y)) :=
        setIntegral_mono_on hL_int ((hw_Q_int.const_mul C_mv).add (hgreen_int.const_mul d))
          hQ_meas hpt
    _ = C_mv * (∫ y in Q, w y s) + d * ∫ y in Q, (ψ y s * Laplacian.laplacian (fun z ↦ w z s) y -
          w y s * Laplacian.laplacian (fun z ↦ ψ z s) y) := by
        rw [integral_add (hw_Q_int.const_mul C_mv) (hgreen_int.const_mul d),
          integral_const_mul, integral_const_mul]
    _ = C_mv * ∫ y in Q, w y s := by rw [hgreen, mul_zero, add_zero]
    _ ≤ C_mv * ∫ y in closedBall x₀ r, w y s := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact setIntegral_mono_set hw_cb_int
          (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ hw.hnonneg y hy s hs_icc)
          (Eventually.of_forall hQ_cb)

/-- Localized parabolic mean-value inequality on `closedBall x₀ r × [t₀ - ρ_t, t₀]` for two
`ParabolicSubsolPiece` functions joined by a non-upward jump `wR y t_s ≤ wL y t_s` at `t_s`. -/
theorem parabolic_mean_value_ineq {n : ℕ} (hn : 0 < n) {d r ρ_t : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hρ : 0 < ρ_t) :
    ∃ C_mv > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t_s : ℝ), t_s ∈ Icc (t₀ - ρ_t) t₀ →
      ∀ (wL wR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        ParabolicSubsolPiece n d x₀ r (t₀ - ρ_t) t_s wL →
        ParabolicSubsolPiece n d x₀ r t_s t₀ wR →
        (∀ y ∈ closedBall x₀ r, wR y t_s ≤ wL y t_s) →
        wR x₀ t₀ ≤
          C_mv * ((∫ s in (t₀ - ρ_t)..t_s, ∫ y in closedBall x₀ r, wL y s) +
            (∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s)) := by
  classical
  set L : ℝ := r / (2 * Real.sqrt n)
  have hL : 0 < L := div_pos hr (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  obtain ⟨C_mv, hC_pos, hmv_bd⟩ := mvTestFunc_uniform_bound hn hd hL hρ
  refine ⟨C_mv, hC_pos, fun x₀ t₀ t_s hts wL wR hwL hwR hjump ↦ ?_⟩
  set Q : Set (EuclideanSpace ℝ (Fin n)) := centeredCube n x₀ L
  have hQ_sub : Q ⊆ ball x₀ r := centeredCube_subset_ball hn hr x₀
  have hQ_cb : Q ⊆ closedBall x₀ r := hQ_sub.trans ball_subset_closedBall
  have hQ_cp : IsCompact Q := isCompact_centeredCube x₀ L
  have hQ_meas : MeasurableSet Q := measurableSet_centeredCube x₀ L
  have hx₀_Q : x₀ ∈ Q := by
    rw [mem_centeredCube_iff]
    intro i; simp only [le_add_iff_nonneg_right, sub_le_self_iff]; exact ⟨hL.le, hL.le⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ if y ∈ Q then wR y t₀ *
      spatialCutoff x₀ L y else 0
  have hsc_x₀ : spatialCutoff x₀ L x₀ = 1 :=
    spatialCutoff_one_inner hL fun i ↦ by simp only [sub_self, abs_zero]; positivity
  have hg_x₀ : g x₀ = wR x₀ t₀ := by
    dsimp only [g]
    simp only [hx₀_Q, ↓reduceIte, hsc_x₀, mul_one]
  have hwR_t₀_cont : ContinuousOn (fun y ↦ wR y t₀) (closedBall x₀ r) :=
    hwR.hcont.comp ((continuousOn_id (s := closedBall x₀ r)).prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy ⟨hts.2, le_rfl⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : ∃ i : Fin n, (3 / 4 : ℝ) * L < |y i - x₀ i|
    · obtain ⟨i, hi⟩ := hy
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) * L < |z i - x₀ i|} :=
        isOpen_lt continuous_const
          (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub continuous_const))
      have hev : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hi] with z hz
        dsimp only [g]
        by_cases hzQ : z ∈ Q
        · simp [hzQ, spatialCutoff_zero_outer hL ⟨i, hz.le⟩]
        · simp [hzQ]
      exact continuousAt_const.congr hev.symm
    · push Not at hy
      have hball_Q : ball y (L / 4) ⊆ Q := fun z hz ↦ by
        rw [mem_centeredCube_iff]
        intro i
        have hzy : |z i - y i| < L / 4 :=
          (euc_coord_abs_le_norm (z - y) i).trans_lt
            (by simpa [PiLp.sub_apply, dist_eq_norm] using hz)
        have hzx : |z i - x₀ i| ≤ L := by
          calc |z i - x₀ i| ≤ |z i - y i| + |y i - x₀ i| := abs_sub_le (z i) (y i) (x₀ i)
            _ ≤ L / 4 + (3 / 4 : ℝ) * L := add_le_add hzy.le (hy i)
            _ = L := by ring
        have hab := abs_le.mp hzx
        exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
      have hev : g =ᶠ[𝓝 y] fun z ↦ wR z t₀ * spatialCutoff x₀ L z := by
        filter_upwards [ball_mem_nhds y (by positivity : 0 < L / 4)] with z hz
        dsimp only [g]
        simp only [hball_Q hz, ↓reduceIte]
      have hwR_at : ContinuousAt (fun z ↦ wR z t₀) y :=
        (hwR_t₀_cont.mono (hball_Q.trans hQ_cb)).continuousAt
          (ball_mem_nhds y (by positivity : 0 < L / 4))
      have hprod_at : ContinuousAt (fun z ↦ wR z t₀ * spatialCutoff x₀ L z) y :=
        hwR_at.mul (contDiff_spatialCutoff x₀ L).continuous.continuousAt
      exact hprod_at.congr hev.symm
  obtain ⟨M₀, hM₀⟩ := hQ_cp.bddAbove_image hg_cont.continuousOn.norm
  have hg_bd : ∀ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ max M₀ 0 := fun y ↦ by
    by_cases hy : y ∈ Q
    · exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · dsimp only [g]
      simp only [hy, ↓reduceIte, norm_zero]
      exact le_max_right _ _
  have hconv_tend : Tendsto (fun ε : ℝ ↦ ∫ z, hk (d * ε) (x₀ - z) * g z)
      (𝓝[>] 0) (𝓝 (wR x₀ t₀)) := by
    have hbase := tendsto_integral_hk hd hg_cont hg_bd x₀
    rw [hg_x₀] at hbase
    exact hbase
  refine le_of_tendsto hconv_tend (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
  change 0 < ε at hε
  have hleft := piece_energy_ineq hn hd hr hε hC_pos hts.1 le_rfl hts.2 hwL
    fun y t ht ↦ hmv_bd x₀ t₀ ε hε y ht
  have hright := piece_energy_ineq hn hd hr hε hC_pos hts.2 hts.1 le_rfl hwR
    fun y t ht ↦ hmv_bd x₀ t₀ ε hε y ht
  have hleft_zero :
      (∫ y in Q, wL y (t₀ - ρ_t) * mvTestFunc d t₀ ρ_t ε x₀ L y (t₀ - ρ_t)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    simp [mvTestFunc, timeCutoff_zero_left]
  rw [hleft_zero, sub_zero] at hleft
  have hjump_int :
      (∫ y in Q, wR y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s) ≤
        ∫ y in Q, wL y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s := by
    have hmvL_cont : ContinuousOn (Function.uncurry (mvTestFunc d t₀ ρ_t ε x₀ L))
        (Q ×ˢ Icc (t₀ - ρ_t) t_s) :=
      (continuousOn_mvTestFunc hd hε x₀ L hts.2).mono (prod_mono (subset_univ _) Subset.rfl)
    have hmvR_cont : ContinuousOn (Function.uncurry (mvTestFunc d t₀ ρ_t ε x₀ L))
        (Q ×ˢ Icc t_s t₀) :=
      (continuousOn_mvTestFunc hd hε x₀ L le_rfl).mono (prod_mono (subset_univ _) Subset.rfl)
    have hR_int : IntegrableOn (fun y ↦ wR y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s) Q :=
      (((hwR.hcont.mono (prod_mono hQ_cb Subset.rfl)).mul hmvR_cont).comp
        ((continuousOn_id (s := Q)).prodMk continuousOn_const)
          fun y hy ↦ mk_mem_prod hy ⟨le_rfl, hts.2⟩).integrableOn_compact hQ_cp
    have hL_int : IntegrableOn (fun y ↦ wL y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s) Q :=
      (((hwL.hcont.mono (prod_mono hQ_cb Subset.rfl)).mul hmvL_cont).comp
        ((continuousOn_id (s := Q)).prodMk continuousOn_const)
          fun y hy ↦ mk_mem_prod hy ⟨hts.1, le_rfl⟩).integrableOn_compact hQ_cp
    refine setIntegral_mono_on hR_int hL_int hQ_meas fun y hy ↦ ?_
    have hmv_nn : 0 ≤ mvTestFunc d t₀ ρ_t ε x₀ L y t_s :=
      mul_nonneg (mul_nonneg (spatialCutoff_bounds x₀ L y).1 (timeCutoff_bounds t₀ ρ_t t_s).1)
        (hk_pos (mul_pos hd (by linarith [hts.2])) _).le
    exact mul_le_mul_of_nonneg_right (hjump y (hQ_cb hy)) hmv_nn
  have hconv_eq :
      (∫ z, hk (d * ε) (x₀ - z) * g z) =
        ∫ y in Q, wR y t₀ * mvTestFunc d t₀ ρ_t ε x₀ L y t₀ := by
    calc ∫ z, hk (d * ε) (x₀ - z) * g z
      _ = ∫ z, g z * hk (d * ε) (z - x₀) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [show x₀ - z = -(z - x₀) by abel, hk_neg, mul_comm]
      _ = ∫ z in Q, g z * hk (d * ε) (z - x₀) := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
          dsimp only [g]; simp only [hz, ↓reduceIte, zero_mul]
      _ = ∫ y in Q, wR y t₀ * mvTestFunc d t₀ ρ_t ε x₀ L y t₀ := by
          have htc_t₀ : timeCutoff t₀ ρ_t t₀ = 1 := timeCutoff_one_right hρ (by linarith)
          refine setIntegral_congr_fun hQ_meas fun y hy ↦ ?_
          dsimp only [g, mvTestFunc, mvKernel]
          simp only [hy, ↓reduceIte, htc_t₀, mul_one,
            show t₀ + ε - t₀ = ε by ring, mul_assoc]
  rw [hconv_eq]
  calc ∫ y in Q, wR y t₀ * mvTestFunc d t₀ ρ_t ε x₀ L y t₀
      ≤ (∫ y in Q, wR y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s) +
          C_mv * ∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s := by linarith [hright]
    _ ≤ (∫ y in Q, wL y t_s * mvTestFunc d t₀ ρ_t ε x₀ L y t_s) +
          C_mv * ∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s := by linarith [hjump_int]
    _ ≤ C_mv * (∫ s in (t₀ - ρ_t)..t_s, ∫ y in closedBall x₀ r, wL y s) +
          C_mv * ∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s := by linarith [hleft]
    _ = C_mv * ((∫ s in (t₀ - ρ_t)..t_s, ∫ y in closedBall x₀ r, wL y s) +
          (∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s)) := by ring

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
