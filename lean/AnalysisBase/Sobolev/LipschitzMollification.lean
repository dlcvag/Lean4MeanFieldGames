/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzWeak

/-!
# Mollification of Lipschitz Functions and Jensen's Inequality for Gradients

This file proves the analytical facts about mollification of Lipschitz functions used in the proof
of Theorem 2.32 (`chapter2-HJ.tex`, lines 1170–1204) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Main results

* `contDiff_mollify_lipschitz`: `ρ ⋆ u` is `C^∞` for Lipschitz `u` and smooth compactly supported
  `ρ`.
* `lipschitzWith_mollify`: `ρ ⋆ u` is `K`-Lipschitz when `u` is `K`-Lipschitz and `ρ ≥ 0` has
  integral `1`.
* `abs_mollify_sub_le`: `|(ρ ⋆ u) x - u x| ≤ K * ε` uniformly on `ℝⁿ` when
  `tsupport ρ ⊆ closedBall 0 ε`.
* `gradient_mollify_eq_integral`, `gradient_mollify_eq_integral_sub`:
  `gradient (ρ ⋆ u) x = ∫ y, ρ (x - y) • gradient u y = ∫ y, ρ y • gradient u (x - y)`.
* `convexOn_map_gradient_mollify_le`, `convexOn_map_gradient_mollify_le_sub`: Jensen's inequality
  `Φ (gradient (ρ ⋆ u) x) ≤ ∫ y, ρ (x - y) * Φ (gradient u y)` for convex `Φ : ℝⁿ → ℝ`.
* `convexOn_map_gradient_mollify_modulus_le`: Jensen's inequality with an `x`-modulus bound `ω`,
  as used directly in Theorem 2.32.
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure Metric ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution RealInnerProductSpace

namespace AnalysisBase.Sobolev

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma hasCompactSupport_of_tsupport_subset_closedBall {n : ℕ}
    {ρ : E n → ℝ} {ε : ℝ}
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : E n) ε) :
    HasCompactSupport ρ :=
  (isCompact_closedBall (0 : E n) ε).of_isClosed_subset (isClosed_tsupport ρ) hρ_supp

private lemma gradient_apply_eq_fderiv_single {n : ℕ} (f : E n → ℝ) (x : E n) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient]
    exact InnerProductSpace.toDual_symm_apply
  rw [← h1, PiLp.inner_apply]
  simp

private lemma gradient_eq_toLp_fderiv {n : ℕ} (f : E n → ℝ) (x : E n) :
    gradient f x = WithLp.toLp 2 (fun i : Fin n => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  ext i
  exact gradient_apply_eq_fderiv_single f x i

private lemma convolution_eq_integral_sub {n : ℕ} (ρ u : E n → ℝ) (x : E n) :
    (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = ∫ y, ρ y * u (x - y) := by
  simp [convolution_def]

private lemma integrable_rho_mul_cont {n : ℕ}
    {ρ g : E n → ℝ}
    (hρ_cont : Continuous ρ) (hρ_comp : HasCompactSupport ρ)
    (hg_cont : Continuous g) :
    Integrable (fun y => ρ y * g y) volume :=
  (hρ_cont.mul hg_cont).integrable_of_hasCompactSupport (hρ_comp.mul_right)

/-- **Smoothness of mollification** (`chapter2-HJ.tex`, line 1181):
The mollification `ρ ⋆ u` of a Lipschitz function `u : ℝⁿ → ℝ` against a smooth compactly
supported mollifier `ρ` is `C^∞`. -/
theorem contDiff_mollify_lipschitz {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) :
    ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) :=
  (hasCompactSupport_of_tsupport_subset_closedBall hρ_supp).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ_smooth hu.continuous.locallyIntegrable

/-- **Lipschitz preservation under mollification** (`chapter2-HJ.tex`, lines 1179–1181):
If `u` is `K`-Lipschitz and `ρ ≥ 0` is continuous, supported in `closedBall 0 ε`, and has
integral `1`, then `ρ ⋆ u` is `K`-Lipschitz. -/
theorem lipschitzWith_mollify {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_cont : Continuous ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hρ_int : ∫ x, ρ x = 1) :
    LipschitzWith K (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  rw [lipschitzWith_iff_dist_le_mul]
  intro x z
  rw [Real.dist_eq, convolution_eq_integral_sub, convolution_eq_integral_sub]
  have hint_x : Integrable (fun y => ρ y * u (x - y)) volume :=
    integrable_rho_mul_cont hρ_cont hρ_comp
      (hu.continuous.comp (continuous_const.sub continuous_id))
  have hint_z : Integrable (fun y => ρ y * u (z - y)) volume :=
    integrable_rho_mul_cont hρ_cont hρ_comp
      (hu.continuous.comp (continuous_const.sub continuous_id))
  rw [← integral_sub hint_x hint_z]
  have hrew : (fun y => ρ y * u (x - y) - ρ y * u (z - y)) =
      fun y => ρ y * (u (x - y) - u (z - y)) := by
    ext y; ring
  rw [hrew]
  have hnorm : |∫ y, ρ y * (u (x - y) - u (z - y))| ≤
      ∫ y, |ρ y * (u (x - y) - u (z - y))| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => ρ y * (u (x - y) - u (z - y)))
  have hdom : Integrable (fun y => ρ y * ((K : ℝ) * dist x z)) volume :=
    (hρ_cont.integrable_of_hasCompactSupport hρ_comp).mul_const _
  have hle : (∫ y, |ρ y * (u (x - y) - u (z - y))|) ≤
      ∫ y, ρ y * ((K : ℝ) * dist x z) := by
    refine integral_mono
      ((hint_x.sub hint_z).congr (Eventually.of_forall fun y => by
        dsimp only [Pi.sub_apply]; ring)).norm
      hdom fun y => ?_
    rw [abs_mul, abs_of_nonneg (hρ_nonneg y)]
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
    have hlip := hu.dist_le_mul (x - y) (z - y)
    have hd : dist (x - y) (z - y) = dist x z := by simp [dist_eq_norm]
    rwa [Real.dist_eq, hd] at hlip
  rw [integral_mul_const, hρ_int, one_mul] at hle
  exact hnorm.trans hle

/-- **Uniform approximation of a Lipschitz function by its mollification** (`chapter2-HJ.tex`,
line 1181):
If `u` is `K`-Lipschitz and `ρ ≥ 0` is continuous, supported in `closedBall 0 ε` (`0 ≤ ε`), and
has integral `1`, then `|(ρ ⋆ u) x - u x| ≤ K * ε` for every `x ∈ ℝⁿ`. -/
theorem abs_mollify_sub_le {n : ℕ} {K : ℝ≥0} {ε : ℝ} (_hε : 0 ≤ ε)
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_cont : Continuous ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hρ_int : ∫ x, ρ x = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    |(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x - u x| ≤ (K : ℝ) * ε := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  rw [convolution_eq_integral_sub]
  have hint_x : Integrable (fun y => ρ y * u (x - y)) volume :=
    integrable_rho_mul_cont hρ_cont hρ_comp
      (hu.continuous.comp (continuous_const.sub continuous_id))
  have hint_c : Integrable (fun y => ρ y * u x) volume :=
    (hρ_cont.integrable_of_hasCompactSupport hρ_comp).mul_const (u x)
  have hux : u x = ∫ y, ρ y * u x := by
    rw [integral_mul_const, hρ_int, one_mul]
  conv_lhs => rw [hux]
  rw [← integral_sub hint_x hint_c]
  have hrew : (fun y => ρ y * u (x - y) - ρ y * u x) = fun y => ρ y * (u (x - y) - u x) := by
    ext y; ring
  rw [hrew]
  have hnorm : |∫ y, ρ y * (u (x - y) - u x)| ≤ ∫ y, |ρ y * (u (x - y) - u x)| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => ρ y * (u (x - y) - u x))
  have hdom : Integrable (fun y => ρ y * ((K : ℝ) * ε)) volume :=
    (hρ_cont.integrable_of_hasCompactSupport hρ_comp).mul_const _
  have hle : (∫ y, |ρ y * (u (x - y) - u x)|) ≤ ∫ y, ρ y * ((K : ℝ) * ε) := by
    refine integral_mono
      ((hint_x.sub hint_c).congr (Eventually.of_forall fun y => by
        dsimp only [Pi.sub_apply]; ring)).norm
      hdom fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · have hy_ball : ‖y‖ ≤ ε := by
        simpa using hρ_supp hy
      rw [abs_mul, abs_of_nonneg (hρ_nonneg y)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
      have hlip := hu.dist_le_mul (x - y) x
      have hd : dist (x - y) x = ‖y‖ := by simp
      rw [Real.dist_eq, hd] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hy_ball K.coe_nonneg)
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hρ0]
  rw [integral_mul_const, hρ_int, one_mul] at hle
  exact hnorm.trans hle

private lemma integrable_rho_sub_smul_gradient {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : E n → ℝ}
    (hu : LipschitzWith K u)
    (hρ_cont : Continuous ρ)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : E n) ε)
    (x : E n) :
    Integrable (fun y => ρ (x - y) • gradient u y) volume := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hu
  have hgrad_eq : gradient u =
      fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    funext (gradient_eq_toLp_fderiv u)
  rw [hgrad_eq]
  have hφ_cont : Continuous (fun y => ρ (x - y)) :=
    hρ_cont.comp (continuous_const.sub continuous_id)
  have hφ_comp : HasCompactSupport (fun y => ρ (x - y)) :=
    hρ_comp.comp_homeomorph (Homeomorph.subLeft x)
  have hsm : AEStronglyMeasurable
      (fun y => ρ (x - y) •
        WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u y (EuclideanSpace.single i 1)))
      volume :=
    hφ_cont.aestronglyMeasurable.smul hgrad_loc.aestronglyMeasurable
  have hdom : Integrable (fun y => |ρ (x - y)| * (K : ℝ)) volume :=
    (hφ_cont.abs.integrable_of_hasCompactSupport hφ_comp.abs).mul_const (K : ℝ)
  refine hdom.mono' hsm ?_
  filter_upwards [hgrad_ae] with y hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- **Gradient of mollification** (`chapter2-HJ.tex`, lines 1196–1197):
For a `K`-Lipschitz function `u : ℝⁿ → ℝ` and a `C¹` compactly supported mollifier `ρ`,
`gradient (ρ ⋆ u) x = ∫ y, ρ (x - y) • gradient u y` for every `x ∈ ℝⁿ`.
(Here `gradient u` agrees with the classical gradient at every point of differentiability, and
defaults to `0` on the Lebesgue-null set where `u` is not differentiable.) -/
theorem gradient_mollify_eq_integral {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x =
      ∫ y, ρ (x - y) • gradient u y := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  have hfd := hρ_comp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    hρ_diff hu.continuous.locallyIntegrable x
  have hfd_eq : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n), volume] u) x :=
    hfd.fderiv
  have hint_grad : Integrable (fun y => ρ (x - y) • gradient u y) volume :=
    integrable_rho_sub_smul_gradient hu hρ_diff.continuous hρ_supp x
  ext i
  rw [gradient_apply_eq_fderiv_single, hfd_eq]
  -- Evaluate LHS coordinate i
  have hproj_rhs : (∫ y, ρ (x - y) • gradient u y) i =
      ∫ y, ρ (x - y) * fderiv ℝ u y (EuclideanSpace.single i 1) := by
    have hcomp := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint_grad
    have hcoord : ∀ w : E n, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) w = w i := fun w => by
      simp [PiLp.inner_apply]
    simpa [hcoord, gradient_apply_eq_fderiv_single, smul_eq_mul] using hcomp.symm
  rw [hproj_rhs]
  -- Evaluate LHS fderiv convolution at e_i
  have hint_fderiv : Integrable (fun t =>
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) (fderiv ℝ ρ t) (u (x - t))) volume := by
    have hcont : Continuous (fun t =>
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) (fderiv ℝ ρ t) (u (x - t))) := by
      have hf' : Continuous (fderiv ℝ ρ) := hρ_diff.continuous_fderiv one_ne_zero
      have hu' : Continuous (fun t => u (x - t)) :=
        hu.continuous.comp (continuous_const.sub continuous_id)
      exact ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)).continuous₂.comp (hf'.prodMk hu')
    have hcomp : HasCompactSupport (fun t =>
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) (fderiv ℝ ρ t) (u (x - t))) := by
      refine (hρ_comp.fderiv ℝ).mono fun t ht => ?_
      intro h0
      apply ht
      simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hlhs_eval :
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n), volume] u) x)
        (EuclideanSpace.single i 1) =
      ∫ y, fderiv ℝ ρ (x - y) (EuclideanSpace.single i 1) * u y := by
    rw [convolution_def]
    have happ := ContinuousLinearMap.integral_apply hint_fderiv (EuclideanSpace.single i 1)
    rw [happ]
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun t => (((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) (fderiv ℝ ρ t) (u (x - t)))
        (EuclideanSpace.single i 1)) volume x
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [sub_sub_cancel]
  rw [hlhs_eval]
  -- Apply integration by parts (lipschitz_weak_gradient) with φ(y) = ρ(x - y)
  let φ : E n → ℝ := fun y => ρ (x - y)
  have hφ_diff : ContDiff ℝ 1 φ := hρ_diff.comp (contDiff_const.sub contDiff_id)
  have hφ_comp : HasCompactSupport φ := hρ_comp.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨_, _, _, _, hibp⟩ := lipschitz_weak_gradient hu
  have hibp_i := hibp i φ hφ_diff hφ_comp
  have hφ_fderiv : ∀ y, fderiv ℝ φ y (EuclideanSpace.single i 1) =
      -fderiv ℝ ρ (x - y) (EuclideanSpace.single i 1) := by
    intro y
    have hd1 : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
      ((hρ_diff.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hd2 : HasFDerivAt (fun w : E n => x - w) (-ContinuousLinearMap.id ℝ (E n)) y := by
      have h : HasFDerivAt (fun w : E n => x - w)
          ((0 : E n →L[ℝ] E n) - ContinuousLinearMap.id ℝ (E n)) y :=
        (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
      exact h.congr_fderiv (by ext v; simp)
    have hcomp : HasFDerivAt φ ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ (E n))) y :=
      hd1.comp y hd2
    rw [hcomp.fderiv]
    simp
  have h1 : (∫ y, u y * fderiv ℝ φ y (EuclideanSpace.single i 1)) =
      -∫ y, fderiv ℝ ρ (x - y) (EuclideanSpace.single i 1) * u y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hφ_fderiv y]
    ring
  have h2 : (∫ y, fderiv ℝ u y (EuclideanSpace.single i 1) * φ y) =
      ∫ y, ρ (x - y) * fderiv ℝ u y (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [φ]
    ring
  linarith

/-- Change-of-variables form of `gradient_mollify_eq_integral`:
`gradient (ρ ⋆ u) x = ∫ y, ρ y • gradient u (x - y)`. -/
theorem gradient_mollify_eq_integral_sub {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x =
      ∫ y, ρ y • gradient u (x - y) := by
  rw [gradient_mollify_eq_integral hu hρ_diff hρ_supp x]
  have h := MeasureTheory.integral_sub_left_eq_self (fun y => ρ (x - y) • gradient u y) volume x
  simpa only [sub_sub_cancel] using h.symm

/-- **Jensen's inequality for the gradient of a mollified Lipschitz function**
(`chapter2-HJ.tex`, lines 1195–1199):
For `u` `K`-Lipschitz, `ρ ≥ 0` a `C¹` normalized mollifier supported in `closedBall 0 ε`, and
`Φ : ℝⁿ → ℝ` convex, `Φ (gradient (ρ ⋆ u) x) ≤ ∫ y, ρ (x - y) * Φ (gradient u y)`. -/
theorem convexOn_map_gradient_mollify_le {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hρ_int : ∫ x, ρ x = 1)
    (hΦ : ConvexOn ℝ Set.univ Φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Φ (gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x) ≤
      ∫ y, ρ (x - y) * Φ (gradient u y) := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp (hΦ.continuousOn isOpen_univ)
  let w : E n → ℝ := fun y => ρ (x - y)
  have hw_cont : Continuous w := hρ_diff.continuous.comp (continuous_const.sub continuous_id)
  have hw_comp : HasCompactSupport w := hρ_comp.comp_homeomorph (Homeomorph.subLeft x)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y => hρ_nonneg (x - y)
  have hw_int_fun : Integrable w volume := hw_cont.integrable_of_hasCompactSupport hw_comp
  have hw_int : ∫ y, w y = 1 := by
    have h := MeasureTheory.integral_sub_left_eq_self ρ volume x
    simpa [w, hρ_int] using h
  let μ : Measure (E n) := volume.withDensity (fun y => ENNReal.ofReal (w y))
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int_fun (Eventually.of_forall hw_nonneg)]
    rw [hw_int, ENNReal.ofReal_one]
  have hdens_meas : Measurable (fun y => ENNReal.ofReal (w y)) :=
    ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hdens_lt_top : ∀ᵐ y ∂volume, ENNReal.ofReal (w y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hu
  have hgrad_eq : gradient u =
      fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    funext (gradient_eq_toLp_fderiv u)
  have hgrad_norm_ae : ∀ᵐ y ∂volume, ‖gradient u y‖ ≤ (K : ℝ) := by
    rw [hgrad_eq]; exact hgrad_ae
  have hgrad_asm : AEStronglyMeasurable (gradient u) volume := by
    rw [hgrad_eq]; exact hgrad_loc.aestronglyMeasurable
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hgrad_int_μ : Integrable (gradient u) μ :=
    Integrable.of_bound (hgrad_asm.mono_ac hμ_ac) (K : ℝ) (hμ_ac.ae_le hgrad_norm_ae)
  -- Φ ∘ gradient u is bounded a.e. by compactness of closedBall 0 K
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E n) (K : ℝ)).exists_bound_of_continuousOn
    hΦ_cont.continuousOn
  have hΦ_grad_int_μ : Integrable (Φ ∘ gradient u) μ := by
    refine Integrable.of_bound ((hΦ_cont.comp_aestronglyMeasurable hgrad_asm).mono_ac hμ_ac) B ?_
    filter_upwards [hμ_ac.ae_le hgrad_norm_ae] with y hy
    exact hB (gradient u y) (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  have hjensen := hΦ.map_integral_le hΦ_cont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hgrad_int_μ hΦ_grad_int_μ
  have hint_grad_eq : ∫ y, gradient u y ∂μ = ∫ y, w y • gradient u y := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nonneg y)]
  have hint_Φ_eq : ∫ y, Φ (gradient u y) ∂μ = ∫ y, w y * Φ (gradient u y) := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul]
  rw [hint_grad_eq, hint_Φ_eq] at hjensen
  rw [gradient_mollify_eq_integral hu hρ_diff hρ_supp x]
  exact hjensen

/-- Change-of-variables form of `convexOn_map_gradient_mollify_le`:
`Φ (gradient (ρ ⋆ u) x) ≤ ∫ y, ρ y * Φ (gradient u (x - y))`. -/
theorem convexOn_map_gradient_mollify_le_sub {n : ℕ} {K : ℝ≥0} {ε : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hρ_int : ∫ x, ρ x = 1)
    (hΦ : ConvexOn ℝ Set.univ Φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Φ (gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x) ≤
      ∫ y, ρ y * Φ (gradient u (x - y)) := by
  have h := convexOn_map_gradient_mollify_le hu hρ_diff hρ_nonneg hρ_supp hρ_int hΦ x
  have hchg := MeasureTheory.integral_sub_left_eq_self
    (fun y => ρ (x - y) * Φ (gradient u y)) volume x
  have hchg' : (∫ y, ρ (x - y) * Φ (gradient u y)) = ∫ y, ρ y * Φ (gradient u (x - y)) := by
    simpa only [sub_sub_cancel] using hchg.symm
  exact h.trans_eq hchg'

/-- **Jensen's inequality with spatial modulus of continuity** (`chapter2-HJ.tex`, lines 1188–1197):
If `H : ℝⁿ → ℝⁿ → ℝ` is convex in `p` and satisfies `|H (x - y) p - H x p| ≤ ω` whenever
`‖y‖ ≤ ε` and `‖p‖ ≤ K`, then
`H x (gradient (ρ ⋆ u) x) - ω ≤ ∫ y, ρ y * H (x - y) (gradient u (x - y))`. -/
theorem convexOn_map_gradient_mollify_modulus_le {n : ℕ} {K : ℝ≥0} {ε ω : ℝ}
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hρ_int : ∫ x, ρ x = 1)
    (x : EuclideanSpace ℝ (Fin n))
    (hH_conv : ConvexOn ℝ Set.univ (H x))
    (hH_int : Integrable (fun y => ρ y * H (x - y) (gradient u (x - y))) MeasureTheory.volume)
    (hH_mod : ∀ y p, ‖y‖ ≤ ε → ‖p‖ ≤ (K : ℝ) → |H (x - y) p - H x p| ≤ ω) :
    H x (gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] u) x) - ω ≤
      ∫ y, ρ y * H (x - y) (gradient u (x - y)) := by
  have hρ_comp := hasCompactSupport_of_tsupport_subset_closedBall hρ_supp
  have hΦ_cont : Continuous (H x) := continuousOn_univ.mp (hH_conv.continuousOn isOpen_univ)
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hu
  have hgrad_eq : gradient u =
      fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    funext (gradient_eq_toLp_fderiv u)
  have hgrad_norm_ae : ∀ᵐ y ∂volume, ‖gradient u (x - y)‖ ≤ (K : ℝ) := by
    have hmeas : MeasurePreserving (fun y : E n => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have : ∀ᵐ y ∂volume, ‖gradient u y‖ ≤ (K : ℝ) := by rw [hgrad_eq]; exact hgrad_ae
    exact hmeas.quasiMeasurePreserving.ae this
  have hgrad_asm : AEStronglyMeasurable (fun y => gradient u (x - y)) volume := by
    have hmeas : MeasurePreserving (fun y : E n => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have h1 : AEStronglyMeasurable (gradient u) volume := by
      rw [hgrad_eq]; exact hgrad_loc.aestronglyMeasurable
    exact h1.comp_measurePreserving hmeas
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E n) (K : ℝ)).exists_bound_of_continuousOn
    hΦ_cont.continuousOn
  have hint_Hx : Integrable (fun y => ρ y * H x (gradient u (x - y))) volume := by
    have hdom : Integrable (fun y => ρ y * B) volume :=
      (hρ_diff.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const B
    refine hdom.mono'
      (hρ_diff.continuous.aestronglyMeasurable.mul
        (hΦ_cont.comp_aestronglyMeasurable hgrad_asm)) ?_
    filter_upwards [hgrad_norm_ae] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
    have hBy := hB (gradient u (x - y)) (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    simpa [Real.norm_eq_abs] using hBy
  have hint_ω : Integrable (fun y => ρ y * ω) volume :=
    (hρ_diff.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const ω
  have hle_int : (∫ y, (ρ y * H x (gradient u (x - y)) - ρ y * ω)) ≤
      ∫ y, ρ y * H (x - y) (gradient u (x - y)) := by
    refine integral_mono_ae (hint_Hx.sub hint_ω) hH_int ?_
    filter_upwards [hgrad_norm_ae] with y hy
    by_cases hy_supp : y ∈ tsupport ρ
    · have hy_ball : ‖y‖ ≤ ε := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hy_supp
      have hmod := (abs_le.mp (hH_mod y (gradient u (x - y)) hy_ball hy)).1
      have hmul := mul_le_mul_of_nonneg_left (by linarith : H x (gradient u (x - y)) - ω ≤
        H (x - y) (gradient u (x - y))) (hρ_nonneg y)
      linarith
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
      simp [hρ0]
  rw [integral_sub hint_Hx hint_ω, integral_mul_const, hρ_int, one_mul] at hle_int
  have hjensen := convexOn_map_gradient_mollify_le_sub hu hρ_diff hρ_nonneg hρ_supp hρ_int hH_conv x
  linarith

end AnalysisBase.Sobolev
