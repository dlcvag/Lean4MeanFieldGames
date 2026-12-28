/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.Comparison
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatBallBump

/-!
# From a set of positive measure to a lower bound on a ball, for a supersolution

Let `W ≥ 0` be a supersolution of the heat equation on `closedBall 0 1 × [t₀, t₀ + s]`, with
`W(t₀, ·) ≥ a₀` on a measurable set `E ⊆ ball 0 (1 / 32)` that fills at least half of
`ball 0 (1 / 32)`.  Then `W(t₀ + s, ·) ≥ cA * a₀` on `closedBall 0 (1 / 2)`, for a constant `cA > 0`
depending only on the dimension.  The proof compares `W` with the heat flow of a continuous bump
dominating the indicator of `E`, minus a constant that dominates its values on the lateral boundary.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- A time scale for the first step, small in terms of the dimension. -/
def stageATime (n : ℕ) : ℝ := min ((15 / 16 : ℝ) ^ 2 / (4 * n)) ((611 / 4096 : ℝ) / (n + 2))

lemma stageATime_pos {n : ℕ} (hn : 0 < n) : 0 < stageATime n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold stageATime
  exact lt_min (by positivity) (by positivity)

lemma stageATime_le_unit {n : ℕ} (hn : 0 < n) :
    stageATime n ≤ (15 / 16 : ℝ) ^ 2 / (2 * n) / 2 := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (min_le_left _ _).trans (le_of_eq ?_)
  field_simp
  ring

/-- The volume of the ball of radius `1 / 16` is `2 ^ n` times that of radius `1 / 32`. -/
lemma volume_ball_sixteen {n : ℕ} :
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal =
      2 ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal := by
  rw [Measure.addHaar_ball_of_pos volume _ (by norm_num : (0 : ℝ) < 1 / 16),
    Measure.addHaar_ball_of_pos volume _ (by norm_num : (0 : ℝ) < 1 / 32),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rw [← mul_assoc]
  congr 1
  rw [show ((1 : ℝ) / 16) = 2 * (1 / 32) by norm_num, mul_pow]

/-- The key numerical inequality: the boundary bound is a quarter of the interior bound. -/
lemma stageA_numeric {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ (611 / 4096 : ℝ) / (n + 2)) :
    2 ^ n * ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * s))) ≤
      (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) / 4 := by
  have hP : 0 < (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdiff : (n : ℝ) + 2 ≤ ((15 / 16 : ℝ) ^ 2 - (17 / 32 : ℝ) ^ 2) / (4 * s) := by
    have h1 : ((n : ℝ) + 2) * s ≤ 611 / 4096 := by
      have := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
      calc ((n : ℝ) + 2) * s = s * ((n : ℝ) + 2) := by ring
        _ ≤ 611 / 4096 / ((n : ℝ) + 2) * ((n : ℝ) + 2) := this
        _ = 611 / 4096 := by field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : (2 : ℝ) ^ (n + 2) ≤ Real.exp (((15 / 16 : ℝ) ^ 2 - (17 / 32 : ℝ) ^ 2) / (4 * s)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (n + 2) ≤ (Real.exp 1) ^ (n + 2) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((n + 2 : ℕ) * 1) := (Real.exp_nat_mul 1 (n + 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  have e1 : Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * s)) =
      Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) *
        Real.exp (-(((15 / 16 : ℝ) ^ 2 - (17 / 32 : ℝ) ^ 2) / (4 * s))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(((15 / 16 : ℝ) ^ 2 - (17 / 32 : ℝ) ^ 2) / (4 * s))) ≤
      ((2 : ℝ) ^ (n + 2))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  rw [e1]
  have hpos : 0 < Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) := Real.exp_pos _
  calc 2 ^ n * ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) *
        Real.exp (-(((15 / 16 : ℝ) ^ 2 - (17 / 32 : ℝ) ^ 2) / (4 * s)))))
      ≤ 2 ^ n * ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) *
        ((2 : ℝ) ^ (n + 2))⁻¹)) := by gcongr
    _ = (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)) / 4 := by
        rw [pow_add]; field_simp; try norm_num

/-- The lower Gaussian value at time `s` and radius `17 / 32`. -/
def stageALow (n : ℕ) : ℝ :=
  (4 * Real.pi * stageATime n) ^ (-(n : ℝ) / 2) *
    Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * stageATime n))

/-- The constant of the first step. -/
def stageAConst (n : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal * stageALow n / 8

lemma stageALow_pos (n : ℕ) {hn : 0 < n} : 0 < stageALow n := by
  unfold stageALow
  have := stageATime_pos hn
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma stageAConst_pos {n : ℕ} (hn : 0 < n) : 0 < stageAConst n := by
  unfold stageAConst
  have hV : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have := stageALow_pos n (hn := hn)
  positivity

set_option maxHeartbeats 400000 in
/-- The comparison step of `stage_A`: below `W` by a multiple of the heat flow of a bump minus a
constant dominating its values on the lateral boundary. -/
lemma stage_A_compare {n : ℕ} {t₀ s c H : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) (hs : 0 < s) (hc0 : 0 < c)
    (hH0 : 0 ≤ H) {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc t₀ (t₀ + s) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hnn : ∀ t ∈ Icc t₀ (t₀ + s), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ W t y)
    (hreg : ∀ t ∈ Ioo t₀ (t₀ + s), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (fun σ ↦ W σ y) t ∧ ContDiffAt ℝ 2 (W t) y ∧
        0 ≤ deriv (fun σ ↦ W σ y) t - Laplacian.laplacian (W t) y)
    (hW0g : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, c * g y ≤ W t₀ y)
    (hup : ∀ τ : ℝ, 0 < τ → τ ≤ s → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      heatCauchy g x τ ≤ H) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      c * (heatCauchy g y s - H) ≤ W (t₀ + s) y := by
  intro y₁ hy₁1
  have hts : t₀ + s ∈ Icc t₀ (t₀ + s) := ⟨by linarith, le_rfl⟩
  set Z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t y ↦ W t y - c * bumpFlow g (t - t₀) y + c * H with hZ
  have hZ_cont : ContinuousOn (Function.uncurry Z)
      (Icc t₀ (t₀ + s) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hflow : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ bumpFlow g (p.1 - t₀) p.2)
        (Icc t₀ (t₀ + s) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, p.1 - t₀))
          (Icc t₀ (t₀ + s) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
          {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2} := fun p hp ↦ by
        simp only [mem_setOf_eq]
        linarith [(mem_prod.mp hp).1.1]
      exact (continuousOn_bumpFlow hg).comp
        ((continuous_snd.prodMk (continuous_fst.sub continuous_const)).continuousOn) hmaps
    exact (hcont.sub (continuousOn_const.mul hflow)).add continuousOn_const
  have hZ_reg : ∀ t ∈ Ioo t₀ (t₀ + s), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (fun σ ↦ Z σ y) t ∧ ContDiffAt ℝ 2 (Z t) y ∧
        0 ≤ deriv (fun σ ↦ Z σ y) t - Laplacian.laplacian (Z t) y := by
    intro t ht y hy
    obtain ⟨hd, hcd, hp⟩ := hreg t ht y hy
    have hτ : 0 < t - t₀ := sub_pos.mpr ht.1
    have hev : (fun σ ↦ bumpFlow g (σ - t₀) y) =ᶠ[𝓝 t] fun σ ↦ heatCauchy g y (σ - t₀) := by
      filter_upwards [Ioi_mem_nhds ht.1] with σ hσ
      exact bumpFlow_of_pos g (sub_pos.mpr hσ) y
    have hdh : HasDerivAt (fun σ ↦ heatCauchy g y (σ - t₀))
        (deriv (fun σ ↦ heatCauchy g y σ) (t - t₀)) t :=
      ((differentiableAt_heatCauchy_time hg hτ y).hasDerivAt).comp_sub_const t t₀
    have hdfl : HasDerivAt (fun σ ↦ bumpFlow g (σ - t₀) y)
        (deriv (fun σ ↦ heatCauchy g y σ) (t - t₀)) t := hdh.congr_of_eventuallyEq hev
    have hdZ : HasDerivAt (fun σ ↦ Z σ y)
        (deriv (fun σ ↦ W σ y) t - c * deriv (fun σ ↦ heatCauchy g y σ) (t - t₀)) t := by
      have := (hd.hasDerivAt.sub (hdfl.const_mul c)).add_const (c * H)
      simpa [hZ] using this
    have hslice : (fun z ↦ bumpFlow g (t - t₀) z) = fun z ↦ heatCauchy g z (t - t₀) :=
      funext fun z ↦ bumpFlow_of_pos g hτ z
    have hFc : ContDiffAt ℝ 2 (fun z ↦ bumpFlow g (t - t₀) z) y := by
      rw [hslice]; exact contDiffAt_heatCauchy_space hg hτ y
    have hZt : Z t = (W t - c • fun z ↦ bumpFlow g (t - t₀) z) + fun _ ↦ c * H := by
      funext z; simp [hZ]
    have hFc' : ContDiffAt ℝ 2 (c • fun z ↦ bumpFlow g (t - t₀) z) y := hFc.const_smul c
    have hsubc : ContDiffAt ℝ 2 (W t - c • fun z ↦ bumpFlow g (t - t₀) z) y := hcd.sub hFc'
    have hcdZ : ContDiffAt ℝ 2 (Z t) y := by
      rw [hZt]; exact hsubc.add contDiffAt_const
    refine ⟨hdZ.differentiableAt, hcdZ, ?_⟩
    rw [hdZ.deriv, hZt, hsubc.laplacian_add contDiffAt_const,
      hcd.laplacian_sub hFc', InnerProductSpace.laplacian_smul c hFc,
          InnerProductSpace.laplacian_const, hslice]
    have hpde := heatCauchy_pde hg hτ y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, add_zero]
    have h0 : c * (deriv (fun σ ↦ heatCauchy g y σ) (t - t₀) -
        Laplacian.laplacian (fun z ↦ heatCauchy g z (t - t₀)) y) = 0 := by rw [hpde, mul_zero]
    linarith
  have hZ_init : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ Z t₀ y := by
    intro y hy
    have := hW0g y hy
    simp only [hZ, sub_self, bumpFlow_zero]
    nlinarith [mul_nonneg hc0.le hH0]
  have hZ_lat : ∀ t ∈ Icc t₀ (t₀ + s), ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 → 0 ≤ Z t y := by
    intro t ht y hy
    have hy1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [hy]
    have hW := hnn t ht y hy1
    have hfl : bumpFlow g (t - t₀) y ≤ H := by
      rcases (sub_nonneg.mpr ht.1).eq_or_lt with h0 | hpos
      · rw [← h0, bumpFlow_zero]
        have : g y = 0 := by
          by_contra hne
          have := hg.supp y hne
          linarith
        rw [this]; exact hH0
      · rw [bumpFlow_of_pos g hpos]
        exact hup _ hpos (by linarith [ht.2]) y hy
    simp only [hZ]
    nlinarith [mul_le_mul_of_nonneg_left hfl hc0.le]
  have hcmp := parabolic_comparison (by norm_num : (0 : ℝ) < 1) (by linarith : t₀ < t₀ + s)
    hZ_cont hZ_reg hZ_init hZ_lat
  have hz := hcmp (t₀ + s) hts y₁ hy₁1
  simp only [hZ, add_sub_cancel_left] at hz
  rw [bumpFlow_of_pos g hs] at hz
  nlinarith [hz]

/-- The barrier constant: the largest value of the Gaussian at distance `15 / 16` and time
`stageATime n`, times the volume of the support of the bump. -/
def stageABarrier (n : ℕ) : ℝ :=
  ((4 * Real.pi * stageATime n) ^ (-(n : ℝ) / 2) *
    Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * stageATime n))) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal

lemma stageABarrier_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ stageABarrier n := by
  have := stageATime_pos hn
  unfold stageABarrier
  exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (Real.exp_pos _).le)
    ENNReal.toReal_nonneg

lemma stageABarrier_le {n : ℕ} (hn : 0 < n) :
    stageABarrier n ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal *
      stageALow n / 4 := by
  have hs := stageATime_pos hn
  have hnum := stageA_numeric hn hs (min_le_right _ _)
  have hV0' : 0 ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal :=
    ENNReal.toReal_nonneg
  unfold stageABarrier stageALow
  rw [volume_ball_sixteen]
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal
  calc _ = V * (2 ^ n * ((4 * Real.pi * stageATime n) ^ (-(n : ℝ) / 2) *
        Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * stageATime n)))) := by ring
    _ ≤ V * ((4 * Real.pi * stageATime n) ^ (-(n : ℝ) / 2) *
        Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * stageATime n)) / 4) := by gcongr
    _ = _ := by ring

/-- The heat flow of the bump at time `stageATime n` is large on `closedBall 0 (1 / 2)`. -/
lemma stageA_flow_ge {n : ℕ} (hn : 0 < n) {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) (hE : MeasurableSet E)
    (hEsub : E ⊆ ball 0 (1 / 32))
    (hvol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) ≤ 2 * volume E)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal * stageALow n / 2 ≤
      heatCauchy g y (stageATime n) := by
  have hs := stageATime_pos hn
  have hlow := heatCauchy_bump_lower hg hE hEsub hs (mem_closedBall_zero_iff.mp hy)
  have hVE : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal / 2 ≤
      (volume E).toReal := by
    have h2 : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal ≤
        2 * (volume E).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hEsub))) hvol
      simpa [ENNReal.toReal_mul] using this
    linarith
  have hL := stageALow_pos n (hn := hn)
  refine le_trans ?_ hlow
  unfold stageALow at hL ⊢
  exact (mul_le_mul_of_nonneg_right hVE hL.le).trans_eq' (by ring)

/-- A continuous bump below `W t₀` on the unit ball: the continuous replacement of the
indicator function of `E`. -/
lemma stageA_bump {n : ℕ} {t₀ a₀ s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))} (hs : 0 ≤ s)
    (hEne : E.Nonempty) (hEsub : E ⊆ ball 0 (1 / 32)) (ha : 0 < a₀)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc t₀ (t₀ + s) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hnn : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ W t₀ y)
    (hE0 : ∀ y ∈ E, a₀ ≤ W t₀ y) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsBump E g ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, a₀ / 2 * g y ≤ W t₀ y := by
  have hW0 : ContinuousOn (W t₀) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have : ContinuousOn (fun y ↦ Function.uncurry W (t₀, y))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        mk_mem_prod ⟨le_rfl, by linarith⟩ hy
    exact this
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |>.uniformContinuousOn_of_continuous hW0)
    (a₀ / 2) (by linarith)
  have hδpos : 0 < min δ₀ (1 / 32) := lt_min hδ₀ (by norm_num)
  obtain ⟨hg, hgex⟩ := bumpOf_isBump hEne hEsub hδpos (min_le_right _ _)
  refine ⟨bumpOf E (min δ₀ (1 / 32)), hg, fun y hy ↦ ?_⟩
  by_cases hgy : bumpOf E (min δ₀ (1 / 32)) y = 0
  · rw [hgy, mul_zero]; exact hnn y hy
  · obtain ⟨e, he, hde⟩ := hgex y hgy
    have he1 : e ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have := hEsub he
      rw [mem_ball_zero_iff] at this
      rw [mem_closedBall_zero_iff]; linarith
    have h1 := hδ₀' y hy e he1 (lt_of_lt_of_le hde (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hE0 e he
    have hg1 := hg.le_one y
    have h3 : a₀ / 2 ≤ W t₀ y := by linarith [h1.1]
    calc a₀ / 2 * bumpOf E (min δ₀ (1 / 32)) y ≤ a₀ / 2 * 1 :=
          mul_le_mul_of_nonneg_left hg1 (by linarith)
      _ ≤ W t₀ y := by linarith

set_option maxHeartbeats 400000 in
/-- **First step.** A nonnegative supersolution of the heat equation on the unit ball that is at
least `a₀` on a set `E` filling half of `ball 0 (1 / 32)` at time `t₀` is at least
`stageAConst n * a₀` on `closedBall 0 (1 / 2)` at time `t₀ + stageATime n`. -/
theorem stage_A {n : ℕ} (hn : 0 < n) {t₀ a₀ : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasurableSet E) (hEsub : E ⊆ ball 0 (1 / 32))
    (hvol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) ≤ 2 * volume E)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc t₀ (t₀ + stageATime n) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hnn : ∀ t ∈ Icc t₀ (t₀ + stageATime n), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ W t y)
    (hreg : ∀ t ∈ Ioo t₀ (t₀ + stageATime n), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (fun σ ↦ W σ y) t ∧ ContDiffAt ℝ 2 (W t) y ∧
        0 ≤ deriv (fun σ ↦ W σ y) t - Laplacian.laplacian (W t) y)
    (hE0 : ∀ y ∈ E, a₀ ≤ W t₀ y) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      stageAConst n * a₀ ≤ W (t₀ + stageATime n) y := by
  have hs : 0 < stageATime n := stageATime_pos hn
  intro y₁ hy₁
  have hy₁1 : y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall_zero_iff] at hy₁ ⊢; linarith
  have hts : t₀ + stageATime n ∈ Icc t₀ (t₀ + stageATime n) := ⟨by linarith, le_rfl⟩
  have hconst_pos := stageAConst_pos hn
  rcases le_or_gt a₀ 0 with ha | ha
  · exact (mul_nonpos_of_nonneg_of_nonpos hconst_pos.le ha).trans (hnn _ hts y₁ hy₁1)
  have hV0 : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) :=
    Metric.measure_ball_pos _ _ (by norm_num)
  have hEne : E.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty, mul_zero] at hvol
    exact absurd hV0 (not_lt.mpr hvol)
  obtain ⟨g, hg, hW0g⟩ := stageA_bump hs.le hEne hEsub ha hcont
    (fun y hy ↦ hnn t₀ ⟨le_rfl, by linarith⟩ y hy) hE0
  have hs_n : (n : ℝ) / 2 ≤ (15 / 16 : ℝ) ^ 2 / 4 / stageATime n := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : stageATime n ≤ (15 / 16 : ℝ) ^ 2 / (4 * n) := min_le_left _ _
    rw [le_div_iff₀ hs]
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hup : ∀ τ : ℝ, 0 < τ → τ ≤ stageATime n → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      heatCauchy g x τ ≤ stageABarrier n := fun τ hτ hτs x hx ↦
    heatCauchy_bump_upper hg hτ hτs hs_n (by rw [hx])
  have hz := stage_A_compare hg hs (by linarith : 0 < a₀ / 2) (stageABarrier_nonneg hn)
    hcont hnn hreg hW0g hup y₁ hy₁1
  have hflow := stageA_flow_ge hn hg hE hEsub hvol hy₁
  have hbar := stageABarrier_le hn
  have hmul : a₀ / 2 * ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal *
      stageALow n / 4) ≤ a₀ / 2 * (heatCauchy g y₁ (stageATime n) - stageABarrier n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hconst : stageAConst n * a₀ = a₀ / 2 * ((volume (ball (0 : EuclideanSpace ℝ (Fin n))
      (1 / 32))).toReal * stageALow n / 4) := by
    unfold stageAConst; ring
  linarith

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
