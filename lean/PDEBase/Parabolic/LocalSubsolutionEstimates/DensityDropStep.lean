/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatBallStep
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic
import PDEBase.Parabolic.LocalSubsolutionEstimates.Cutoffs

/-!
# The rescaled heat-ball step

Scale-invariant parabolic aspect ratio `parabAspect n d = 2 * unitHeatStep n / d` and density-drop
constant `parabTheta n = heatBallConst n ^ 2`, `0 < parabTheta n ≤ 1`, with the rescaled two-step
density drop for a nonnegative supersolution of `∂ₜ W - Δ W ≥ 0` on a ball of radius `R`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Scale-invariant parabolic cylinder aspect ratio `2 * unitHeatStep n / d = (15 / 16)^2 / (n d)`
for two-step unit-scale propagation. -/
def parabAspect (n : ℕ) (d : ℝ) : ℝ :=
  2 * unitHeatStep n / d

/-- Scale-invariant parabolic density-drop constant `θ_n ∈ (0, 1]` from two unit-scale applications
of `heat_ball_step`. -/
def parabTheta (n : ℕ) : ℝ :=
  (heatBallConst n) ^ 2

theorem parabAspect_pos {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    0 < parabAspect n d := by
  unfold parabAspect
  exact div_pos (mul_pos two_pos (unitHeatStep_pos hn)) hd

theorem parabTheta_pos {n : ℕ} (hn : 0 < n) : 0 < parabTheta n :=
  pow_pos (heatBallConst_pos hn) 2

theorem parabTheta_le_one {n : ℕ} (hn : 0 < n) : parabTheta n ≤ 1 := by
  unfold parabTheta
  nlinarith [heatBallConst_le_one n, heatBallConst_pos hn]

lemma laplacian_comp_add_smul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g (x₀ + R • y)) :
    ContDiffAt ℝ 2 (fun z ↦ g (x₀ + R • z)) y ∧
      Laplacian.laplacian (fun z ↦ g (x₀ + R • z)) y =
        R ^ 2 * Laplacian.laplacian g (x₀ + R • y) := by
  have hg' : ContDiffAt ℝ 2 g (R • y + x₀) := by rw [add_comm (R • y) x₀]; exact hg
  obtain ⟨h1, -, h3⟩ := contDiff_grad_laplacian_comp_affine R x₀ hg'
  have e : (fun z : EuclideanSpace ℝ (Fin n) ↦ g (x₀ + R • z)) =
      fun z ↦ g (R • z + x₀) := funext fun z ↦ by rw [add_comm]
  rw [e, add_comm x₀ (R • y)]
  exact ⟨h1, h3⟩

lemma rescaled_two_step_heat_ball {n : ℕ} (hn : 0 < n) {d R δ τ_lo τ₀ a₀ : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hδ : 0 < δ)
    (hδ_lt : δ < parabAspect n d * R ^ 2 / 16) (ha₀ : 0 < a₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ ball x₀ (R / 32)) (hE_vol : volume (ball x₀ (R / 32)) ≤ 2 * volume E)
    (hspan : τ₀ - τ_lo = parabAspect n d * R ^ 2)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W) (Icc (d * (τ_lo + δ)) (d * τ₀) ×ˢ closedBall x₀ R))
    (hnonneg : ∀ s ∈ Icc (d * (τ_lo + δ)) (d * τ₀), ∀ y ∈ closedBall x₀ R, 0 ≤ W s y)
    (hreg : ∀ s ∈ Ioo (d * (τ_lo + δ)) (d * τ₀), ∀ y ∈ ball x₀ R,
      DifferentiableAt ℝ (fun σ ↦ W σ y) s ∧ ContDiffAt ℝ 2 (W s) y ∧
      0 ≤ deriv (fun σ ↦ W σ y) s - Laplacian.laplacian (W s) y)
    (hinit : ∀ y ∈ E, a₀ ≤ W (d * (τ_lo + δ)) y) :
    ∀ τ ∈ Ioo (τ₀ - parabAspect n d * R ^ 2 / 8) τ₀, ∀ x ∈ closedBall x₀ (R / 4),
      parabTheta n * a₀ ≤ W (d * τ) x := by
  intro τ hτ x hx
  set u : ℝ := unitHeatStep n
  have hu_pos : 0 < u := unitHeatStep_pos hn
  have hu_le : u ≤ (15 * (1 : ℝ) / 16) ^ 2 / (2 * (n : ℝ)) := by simp [u, unitHeatStep]
  have hdSR : d * (parabAspect n d * R ^ 2) = 2 * u * R ^ 2 := by
    dsimp only [u]; unfold parabAspect; field_simp [hd.ne']
  set S_R : ℝ := parabAspect n d * R ^ 2
  set s₀ : ℝ := d * (τ_lo + δ)
  set σ_max : ℝ := d * (S_R - δ) / R ^ 2
  have hS_max_eq : s₀ + R ^ 2 * σ_max = d * τ₀ := by
    dsimp only [s₀, σ_max]
    have heq : τ₀ = τ_lo + S_R := by linarith
    rw [heq]
    field_simp [hR.ne']
    ring
  have hσ_max_gt : (15 / 8 : ℝ) * u < σ_max := by
    dsimp only [σ_max]
    rw [lt_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith [hdSR, hδ_lt]
  set σ_target : ℝ := d * (τ - (τ_lo + δ)) / R ^ 2
  set σ_mid : ℝ := σ_target - u
  have hσ_target_lt : σ_target < σ_max := by
    dsimp only [σ_target, σ_max]
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hR)
    have : τ - (τ_lo + δ) < S_R - δ := by linarith [hτ.2, hspan]
    nlinarith
  have hσ_target_gt : (13 / 8 : ℝ) * u < σ_target := by
    dsimp only [σ_target]
    rw [lt_div_iff₀ (sq_pos_of_pos hR)]
    have hlow : (13 / 16 : ℝ) * S_R < τ - (τ_lo + δ) := by linarith [hτ.1, hδ_lt, hspan]
    nlinarith [hdSR]
  have hσ_mid_gt : u / 2 < σ_mid := by dsimp only [σ_mid]; linarith
  have hσ_mid_lt : σ_mid < u := by
    have hmax_lt : σ_max < 2 * u := by
      dsimp only [σ_max]
      rw [div_lt_iff₀ (sq_pos_of_pos hR)]
      nlinarith [hdSR, hδ]
    dsimp only [σ_mid]; linarith
  let W₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun σ y ↦ W (s₀ + R ^ 2 * σ) (x₀ + R • y)
  have hmap_pt : ∀ {σ y}, σ ∈ Icc 0 σ_max → y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      s₀ + R ^ 2 * σ ∈ Icc s₀ (d * τ₀) ∧ x₀ + R • y ∈ closedBall x₀ R := fun hσ hy ↦ by
    refine ⟨⟨by nlinarith [sq_nonneg R, hσ.1], by nlinarith [sq_nonneg R, hσ.2, hS_max_eq]⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith [mem_closedBall_zero_iff.mp hy]
  have hW₁_cont : ContinuousOn (Function.uncurry W₁) (Icc 0 σ_max ×ˢ closedBall 0 1) := by
    change ContinuousOn
      (Function.uncurry W ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s₀ + R ^ 2 * p.1, x₀ + R • p.2))
      (Icc 0 σ_max ×ˢ closedBall 0 1)
    refine hcont.comp ((continuousOn_const.add (continuousOn_const.mul continuousOn_fst)).prodMk
      (continuousOn_const.add (continuousOn_snd.const_smul R))) ?_
    rintro ⟨σ, y⟩ ⟨hσ, hy⟩
    exact hmap_pt hσ hy
  have hW₁_nn : ∀ σ ∈ Icc 0 σ_max, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ W₁ σ y :=
    fun σ hσ y hy ↦ hnonneg _ (hmap_pt hσ hy).1 _ (hmap_pt hσ hy).2
  have hW₁_reg : ∀ σ ∈ Ioo 0 σ_max, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (fun α ↦ W₁ α y) σ ∧ ContDiffAt ℝ 2 (W₁ σ) y ∧
      0 ≤ deriv (fun α ↦ W₁ α y) σ - Laplacian.laplacian (W₁ σ) y := by
    intro σ hσ y hy
    have hs_in : s₀ + R ^ 2 * σ ∈ Ioo s₀ (d * τ₀) :=
      ⟨by nlinarith [sq_pos_of_pos hR, hσ.1], by nlinarith [sq_pos_of_pos hR, hσ.2, hS_max_eq]⟩
    have hy_in : x₀ + R • y ∈ ball x₀ R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith [mem_ball_zero_iff.mp hy]
    obtain ⟨hdt, hcd, hpde⟩ := hreg _ hs_in _ hy_in
    have hdt₁ : HasDerivAt (fun α ↦ W₁ α y)
        (R ^ 2 * deriv (fun α ↦ W α (x₀ + R • y)) (s₀ + R ^ 2 * σ)) σ := by
      have hlin : HasDerivAt (fun α ↦ s₀ + R ^ 2 * α) (R ^ 2) σ := by
        simpa using ((hasDerivAt_id' σ).const_mul (R ^ 2)).const_add s₀
      change HasDerivAt ((fun α ↦ W α (x₀ + R • y)) ∘ fun α ↦ s₀ + R ^ 2 * α) _ σ
      exact (hdt.hasDerivAt.comp σ hlin).congr_deriv (by ring)
    obtain ⟨hcd₁, hlap₁⟩ := laplacian_comp_add_smul x₀ R hcd
    refine ⟨hdt₁.differentiableAt, hcd₁, ?_⟩
    rw [hdt₁.deriv, hlap₁, ← mul_sub]
    exact mul_nonneg (sq_nonneg R) hpde
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ x₀ + R • y
  have hg_cont : Continuous g := continuous_const.add (continuous_id.const_smul R)
  let E₁ : Set (EuclideanSpace ℝ (Fin n)) := g ⁻¹' E
  have hE₁_meas : MeasurableSet E₁ := hE_meas.preimage hg_cont.measurable
  have hball_pre : g ⁻¹' ball x₀ (R / 32) = ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32) := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
      norm_smul, Real.norm_of_nonneg hR.le, g]
    rw [show R / 32 = R * (1 / 32) by ring, mul_lt_mul_iff_right₀ hR]
  have hE₁_sub : E₁ ⊆ ball 0 (1 / 32) := by rw [← hball_pre]; exact preimage_mono hE_sub
  have hE₁_vol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) ≤ 2 * volume E₁ := by
    have hsc : ∀ s : Set (EuclideanSpace ℝ (Fin n)),
        volume (g ⁻¹' s) = ENNReal.ofReal (|(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹|) *
            volume s :=
      fun s ↦ by
        have hpre : g ⁻¹' s = (R • ·) ⁻¹' ((fun z ↦ x₀ + z) ⁻¹' s) := rfl
        rw [hpre, Measure.addHaar_preimage_smul volume hR.ne', measure_preimage_add]
    rw [← hball_pre]
    dsimp only [E₁]
    rw [hsc (ball x₀ (R / 32)), hsc E]
    have hmul :
        ENNReal.ofReal |(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| *
            volume (ball x₀ (R / 32)) ≤
          ENNReal.ofReal |(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| * (2 * volume E) :=
      by gcongr
    simpa [mul_left_comm] using hmul
  have hsub1 : Icc (0 : ℝ) (0 + u) ⊆ Icc 0 σ_max := by
    simpa only [zero_add] using Icc_subset_Icc_right (by linarith)
  have hstep1 := heat_ball_step hn (t₀ := 0) (a₀ := a₀) ha₀ hE₁_meas hE₁_sub hE₁_vol
    (hW₁_cont.mono (prod_mono hsub1 Subset.rfl))
    (fun σ hσ y hy ↦ hW₁_nn σ (hsub1 hσ) y hy)
    (fun σ hσ y hy ↦ hW₁_reg σ ⟨hσ.1, hσ.2.trans_le (by linarith)⟩ y hy)
    (fun y hy ↦ by simpa [W₁] using hinit (x₀ + R • y) hy)
    σ_mid ⟨by linarith, by linarith⟩
  set c₁ : ℝ := heatBallConst n
  have hc₁_pos : 0 < c₁ := heatBallConst_pos hn
  have hsub2 : Icc σ_mid (σ_mid + u) ⊆ Icc 0 σ_max :=
    Icc_subset_Icc (by linarith) (by dsimp only [σ_mid]; linarith)
  have hball_in : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hy]
  have hvol2 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) ≤ 2 *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) := by
    rw [two_mul]; exact le_self_add
  have hy₀ : R⁻¹ • (x - x₀) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hdist : ‖x - x₀‖ ≤ R / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
    rw [← div_eq_inv_mul, div_le_div_iff₀ hR (by norm_num)]
    linarith
  have hstep2 := heat_ball_step hn (t₀ := σ_mid) (a₀ := c₁ * a₀)
    (mul_pos hc₁_pos ha₀) measurableSet_ball Subset.rfl hvol2
    (hW₁_cont.mono (prod_mono hsub2 Subset.rfl))
    (fun σ hσ y hy ↦ hW₁_nn σ (hsub2 hσ) y hy)
    (fun σ hσ y hy ↦ hW₁_reg σ ⟨lt_of_le_of_lt (by linarith) hσ.1,
      hσ.2.trans_le (by dsimp only [σ_mid]; linarith)⟩ y hy)
    (fun y hy ↦ hstep1 y (hball_in hy))
    σ_target ⟨by linarith, by dsimp only [σ_mid]; linarith⟩ (R⁻¹ • (x - x₀)) hy₀
  have hW₁_eq : W₁ σ_target (R⁻¹ • (x - x₀)) = W (d * τ) x := by
    dsimp only [W₁, σ_target, s₀]
    have ht_eq : d * (τ_lo + δ) + R ^ 2 * (d * (τ - (τ_lo + δ)) / R ^ 2) = d * τ := by
      field_simp [hR.ne']; ring
    have hx_eq : x₀ + R • (R⁻¹ • (x - x₀)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
    rw [ht_eq, hx_eq]
  rw [hW₁_eq] at hstep2
  have hθ_eq : parabTheta n * a₀ = c₁ * (c₁ * a₀) := by
    dsimp only [parabTheta, c₁, u]; ring
  exact hθ_eq ▸ hstep2

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
