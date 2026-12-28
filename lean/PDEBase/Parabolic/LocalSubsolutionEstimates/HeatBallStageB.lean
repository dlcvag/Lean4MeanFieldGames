/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.Comparison

/-!
# Persistence of a positive lower bound for a supersolution of the heat equation

If a nonnegative supersolution of the heat equation on `closedBall 0 1 × [T₁, T₂]` is at least `b`
on `closedBall 0 (1 / 2)` at time `T₁`, then it is at least `b * exp (-μ (T₂ - T₁)) * (9 / 16)` on
`closedBall 0 (1 / 4)` for all `t ∈ [T₁, T₂]`, where `μ = 2 (n + 2) ^ 2`.  The comparison function
is `b * exp (-μ (t - T₁)) * (1 - 4 ‖y‖ ^ 2) ^ 2`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- The time rate `2 (n + 2) ^ 2` of the comparison function. -/
def stageBRate (n : ℕ) : ℝ := 2 * ((n : ℝ) + 2) ^ 2

/-- The spatial profile `(1 - 4 ‖y‖²)²`, vanishing on the sphere of radius `1 / 2`. -/
def stageBProfile {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (1 - 4 * ‖y‖ ^ 2) * (1 - 4 * ‖y‖ ^ 2)

lemma contDiff_stageBProfile {n : ℕ} : ContDiff ℝ 2 (stageBProfile (n := n)) := by
  unfold stageBProfile
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).mul
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma hasFDerivAt_stageB_q {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - 4 * ‖z‖ ^ 2)
      ((-8 : ℝ) • innerSL ℝ y) y := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (4 : ℝ)).const_sub (1 : ℝ)
  convert h using 1
  ext v
  simp
  ring

lemma hasFDerivAt_stageBProfile {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stageBProfile (n := n)) ((-16 * (1 - 4 * ‖y‖ ^ 2)) • innerSL ℝ y) y := by
  have h := (hasFDerivAt_stageB_q y).mul (hasFDerivAt_stageB_q y)
  have hfe : (stageBProfile (n := n)) = (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - 4 * ‖z‖ ^ 2) *
      (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - 4 * ‖z‖ ^ 2) := by
    funext z; rfl
  rw [hfe]
  convert h using 1
  ext v
  simp
  ring

/-- The Laplacian of the profile. -/
lemma laplacian_stageBProfile {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (stageBProfile (n := n)) y =
      -16 * (n : ℝ) * (1 - 4 * ‖y‖ ^ 2) + 128 * ‖y‖ ^ 2 := by
  have hfd : fderiv ℝ (stageBProfile (n := n)) =
      fun z ↦ (-16 * (1 - 4 * ‖z‖ ^ 2)) • innerSL ℝ z :=
    funext fun z ↦ (hasFDerivAt_stageBProfile z).fderiv
  have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -16 * (1 - 4 * ‖z‖ ^ 2))
      ((-16 : ℝ) • ((-8 : ℝ) • innerSL ℝ y)) y :=
    (hasFDerivAt_stageB_q y).const_mul (-16 : ℝ)
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ z)
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hsm := hc.smul hL
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (stageBProfile (n := n))) y := by
    rw [hfd]; exact hsm.differentiableAt
  have hsm' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
      (-16 * (1 - 4 * ‖z‖ ^ 2)) • innerSL ℝ z) _ y := hsm
  rw [laplacian_eq_sum_fderiv_fderiv hdiff, hfd, hsm'.fderiv]
  have hsum : ∑ i : Fin n, (y i) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  calc _ = ∑ i : Fin n, ((-16 * (1 - 4 * ‖y‖ ^ 2)) + 128 * (y i) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hin : ((innerSL ℝ) (EuclideanSpace.single i (1 : ℝ)))
              (EuclideanSpace.single i 1) = 1 := by simp [innerSL_apply_apply]
          simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
          rw [hin]
          ring
    _ = -16 * (n : ℝ) * (1 - 4 * ‖y‖ ^ 2) + 128 * ‖y‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hsum]
          simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Persistence of a lower bound.** A nonnegative supersolution of the heat equation that is at
least `b` on `closedBall 0 (1 / 2)` at time `T₁` is at least `b * exp (-μ (T₂ - T₁)) * (9 / 16)`
on `closedBall 0 (1 / 4)` for `T₁ ≤ t ≤ T₂`, with `μ = stageBRate n`. -/
theorem stage_B {n : ℕ} {T₁ T₂ b : ℝ} (hT : T₁ < T₂) (hb : 0 ≤ b)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc T₁ T₂ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)))
    (hnn : ∀ t ∈ Icc T₁ T₂, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), 0 ≤ W t y)
    (hreg : ∀ t ∈ Ioo T₁ T₂, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      DifferentiableAt ℝ (fun σ ↦ W σ y) t ∧ ContDiffAt ℝ 2 (W t) y ∧
        0 ≤ deriv (fun σ ↦ W σ y) t - Laplacian.laplacian (W t) y)
    (hinit : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), b ≤ W T₁ y) :
    ∀ t ∈ Icc T₁ T₂, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      b * (Real.exp (-stageBRate n * (T₂ - T₁)) * (9 / 16)) ≤ W t y := by
  set μ : ℝ := stageBRate n with hμ
  set K : ℝ → ℝ := fun t ↦ b * Real.exp (-μ * (t - T₁)) with hK
  set Z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t y ↦ W t y - K t * stageBProfile y with hZ
  have hK_nn : ∀ t, 0 ≤ K t := fun t ↦ mul_nonneg hb (Real.exp_pos _).le
  have hK_deriv : ∀ t, HasDerivAt K (-μ * K t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -μ * (s - T₁)) (-μ) t := by
      simpa using ((hasDerivAt_id' t).sub_const T₁).const_mul (-μ)
    have := (h1.exp).const_mul b
    convert this using 1
    simp only [hK]
    ring
  have hψ_bd : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 / 2 →
      0 ≤ stageBProfile y ∧ stageBProfile y ≤ 1 := fun y hy ↦ by
    have hy2 : ‖y‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg y]
    have h0 : 0 ≤ 1 - 4 * ‖y‖ ^ 2 := by linarith
    have h1 : 1 - 4 * ‖y‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
    unfold stageBProfile
    exact ⟨mul_nonneg h0 h0, by nlinarith⟩
  have hZ_cont : ContinuousOn (Function.uncurry Z)
      (Icc T₁ T₂ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) := by
    have hv : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        K p.1 * stageBProfile p.2) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_const)))).mul
        (contDiff_stageBProfile.continuous.comp continuous_snd))
    exact hcont.sub hv.continuousOn
  have hZ_reg : ∀ t ∈ Ioo T₁ T₂, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      DifferentiableAt ℝ (fun σ ↦ Z σ y) t ∧ ContDiffAt ℝ 2 (Z t) y ∧
        0 ≤ deriv (fun σ ↦ Z σ y) t - Laplacian.laplacian (Z t) y := by
    intro t ht y hy
    obtain ⟨hd, hc, hp⟩ := hreg t ht y hy
    have hvd : HasDerivAt (fun σ ↦ K σ * stageBProfile y) (-μ * K t * stageBProfile y) t :=
      (hK_deriv t).mul_const _
    have hZd : HasDerivAt (fun σ ↦ Z σ y)
        (deriv (fun σ ↦ W σ y) t - -μ * K t * stageBProfile y) t :=
      hd.hasDerivAt.sub hvd
    have hψc : ContDiffAt ℝ 2 stageBProfile y := contDiff_stageBProfile.contDiffAt
    have hvc : ContDiffAt ℝ 2 (fun z ↦ K t * stageBProfile z) y := contDiffAt_const.mul hψc
    have hZeq : Z t = W t - (K t) • stageBProfile := by
      funext z; simp [hZ]
    have hvc2 : ContDiffAt ℝ 2 ((K t) • stageBProfile) y := hψc.const_smul (K t)
    refine ⟨hZd.differentiableAt, by rw [hZeq]; exact hc.sub hvc2, ?_⟩
    rw [hZd.deriv, hZeq, hc.laplacian_sub hvc2, InnerProductSpace.laplacian_smul _ hψc,
      laplacian_stageBProfile]
    have hq : 0 ≤ 2 * (((n : ℝ) + 2) * (1 - 4 * ‖y‖ ^ 2) - 4) ^ 2 := by positivity
    have hkey : 0 ≤ μ * stageBProfile y + (-16 * (n : ℝ) * (1 - 4 * ‖y‖ ^ 2) + 128 * ‖y‖ ^ 2) := by
      simp only [hμ, stageBRate, stageBProfile]
      nlinarith [hq]
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (hK_nn t) hkey]
  have hZ_init : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), 0 ≤ Z T₁ y := by
    intro y hy
    have hy' : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hy
    have h1 := (hψ_bd y hy').2
    have h2 := hinit y hy
    have hK1 : K T₁ = b := by simp [hK]
    simp only [hZ, hK1]
    nlinarith
  have hZ_lat : ∀ t ∈ Icc T₁ T₂, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 / 2 → 0 ≤ Z t y := by
    intro t ht y hy
    have h0 : stageBProfile y = 0 := by
      simp [stageBProfile, hy]
      norm_num
    simp only [hZ, h0, mul_zero, sub_zero]
    exact hnn t ht y (by simp [hy])
  have hcmp := parabolic_comparison (by norm_num : (0 : ℝ) < 1 / 2) hT hZ_cont hZ_reg hZ_init hZ_lat
  intro t ht y hy
  have hy' : ‖y‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hy
  have hy2 : ‖y‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg y]
  have hq34 : (3 / 4 : ℝ) ≤ 1 - 4 * ‖y‖ ^ 2 := by linarith
  have hψ9 : 9 / 16 ≤ stageBProfile y := by
    unfold stageBProfile; nlinarith
  have hyb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hz := hcmp t ht y hyb
  simp only [hZ] at hz
  have hexp : Real.exp (-μ * (T₂ - T₁)) ≤ Real.exp (-μ * (t - T₁)) := by
    apply Real.exp_le_exp.mpr
    have hμ0 : 0 ≤ μ := by simp only [hμ, stageBRate]; positivity
    nlinarith [ht.2]
  have hKb : b * Real.exp (-μ * (T₂ - T₁)) ≤ K t := by
    simp only [hK]; exact mul_le_mul_of_nonneg_left hexp hb
  calc b * (Real.exp (-stageBRate n * (T₂ - T₁)) * (9 / 16))
      = (b * Real.exp (-μ * (T₂ - T₁))) * (9 / 16) := by rw [← hμ]; ring
    _ ≤ K t * stageBProfile y := by
        exact mul_le_mul hKb hψ9 (by norm_num) (hK_nn t)
    _ ≤ W t y := by linarith

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
