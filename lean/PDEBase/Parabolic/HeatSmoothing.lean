/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Young
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatKernelIntegrals

/-!
# `L^p` smoothing and gradient estimates for the heat Cauchy problem

Using Young's convolution inequality (`AnalysisBase.Lp.young_convolution_euclidean`) and the heat
kernel integral and gradient bounds (`PDEBase.Parabolic.HeatKernelIntegrals`), we prove the
standard `L^p` contraction, `L^p → L^r` dispersive smoothing, and `L^p` spatial gradient estimates
for `heatCauchy g x t = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy` (Evans, *Partial Differential Equations*,
2nd ed., §2.3.1, formula (5), p. 47) for all `1 ≤ p ≤ r ≤ ∞` (including all endpoints):

1. Pointwise convergence of the convolution integral for every `x ∈ ℝⁿ` and `t > 0` when
   `g ∈ L^p(ℝⁿ)` (`heatCauchy_integrable_of_memLp`).
2. `L^p` contraction: `heatCauchy g · t ∈ L^p(ℝⁿ)` with `‖heatCauchy g · t‖_{L^p} ≤ ‖g‖_{L^p}`
   for all `1 ≤ p ≤ ∞` (`heatCauchy_Lp_contraction`).
3. `L^p → L^r` smoothing for all `1 ≤ p ≤ r ≤ ∞`:
   `‖heatCauchy g · t‖_{L^r} ≤ (4 π)^{-(n/2)(1/p - 1/r)} t^{-(n/2)(1/p - 1/r)} ‖g‖_{L^p}`
   (`heatCauchy_Lp_Lr_decay`).
4. Differentiability in `x` for `t > 0` (`hasFDerivAt_heatCauchy_of_memLp`) and the `L^p`
   gradient estimate `‖D_x (heatCauchy g · t)‖_{L^p} ≤ (2^{n/2} / √t) ‖g‖_{L^p}` for all
   `1 ≤ p ≤ ∞` (`heatCauchy_fderiv_Lp_bound`).

## Main declarations

* `PDEBase.Parabolic.heatCauchy_integrable_of_memLp`: the heat Cauchy integral exists at every `x`.
* `PDEBase.Parabolic.heatCauchy_Lp_contraction`: `L^p` contraction for `1 ≤ p ≤ ∞`.
* `PDEBase.Parabolic.heatCauchy_Lp_Lr_decay`: `L^p → L^r` smoothing for `1 ≤ p ≤ r ≤ ∞`.
* `PDEBase.Parabolic.hasFDerivAt_heatCauchy_of_memLp`: spatial Fréchet derivative of `heatCauchy`.
* `PDEBase.Parabolic.heatCauchy_fderiv_Lp_bound`: `L^p` gradient estimate for `1 ≤ p ≤ ∞`.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap AnalysisBase.Lp
open scoped ENNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Pointwise integrability and convolution identity -/

private theorem exists_holder_conj_ennreal {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ 1 + (⊤ : ℝ≥0∞)⁻¹ = q⁻¹ + p⁻¹ := by
  have hp_inv_le : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hq1 : 1 ≤ q := by
    simp [q]
  have hqinv : q⁻¹ = 1 - p⁻¹ := inv_inv (1 - p⁻¹)
  refine ⟨q, hq1, ?_⟩
  rw [ENNReal.inv_top, add_zero, hqinv, tsub_add_cancel_of_le hp_inv_le]

/-- For every `1 ≤ p ≤ ∞`, `g ∈ L^p(ℝⁿ)`, `t > 0`, and every `x ∈ ℝⁿ`, the heat Cauchy integrand
`y ↦ Φ(x - y, t) g(y)` is Bochner integrable on `ℝⁿ`. -/
theorem heatCauchy_integrable_of_memLp {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) t * g y) volume := by
  obtain ⟨q, hq1, hconj⟩ := exists_holder_conj_ennreal hp
  have hhc : q.HolderConjugate p :=
    ENNReal.holderConjugate_iff.mpr (by simpa using hconj.symm)
  have hΦ : MemLp (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) q volume :=
    memLp_heatKernel ht hq1
  have hconv : ConvolutionExistsAt (fun y => heatKernel n y t) g x
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℝ) hΦ hg x
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t * g (x - y))
      volume := by
    simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv
  simpa only [sub_sub_cancel] using hint1.comp_sub_left x

/-- Pointwise identification of `heatCauchy g · t` with the `lsmul` convolution
`Φ(·, t) ⋆ g` on `ℝⁿ`. -/
theorem heatCauchy_eq_convolution {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatCauchy g x t =
      ((fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] g) x := by
  unfold heatCauchy convolution
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y => heatKernel n y t * g (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel]

/-! ### `L^p` contraction and `L^p → L^r` smoothing estimates -/

/-- **`L^p` contraction for the heat Cauchy problem**: for `1 ≤ p ≤ ∞`, `g ∈ L^p(ℝⁿ)`, and
`t > 0`, `heatCauchy g · t ∈ L^p(ℝⁿ)` with `eLpNorm (heatCauchy g · t) p ≤ eLpNorm g p`. -/
theorem heatCauchy_Lp_contraction {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) p volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) p volume ≤
        eLpNorm g p volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) =
      (fun y => heatKernel n y t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    funext fun x => heatCauchy_eq_convolution g x t
  rw [heq]
  have hΦ : MemLp (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) 1 volume :=
    memLp_heatKernel ht le_rfl
  have hpqr : (1 : ℝ≥0∞) + p⁻¹ = (1 : ℝ≥0∞)⁻¹ + p⁻¹ := by simp
  obtain ⟨_, hmem, hbd⟩ := young_convolution_euclidean le_rfl hp hpqr hΦ hg
  rw [eLpNorm_heatKernel_one ht, one_mul] at hbd
  exact ⟨hmem, hbd⟩

/-- **`L^p → L^r` smoothing estimate for the heat Cauchy problem**: for all `1 ≤ p ≤ r ≤ ∞`
(including all endpoints), `g ∈ L^p(ℝⁿ)`, and `t > 0`, `heatCauchy g · t ∈ L^r(ℝⁿ)` and
`‖heatCauchy g · t‖_{L^r} ≤ (4 π)^{-(n/2)(1/p - 1/r)} t^{-(n/2)(1/p - 1/r)} ‖g‖_{L^p}`. -/
theorem heatCauchy_Lp_Lr_decay {n : ℕ} {p r : ℝ≥0∞} (hp : 1 ≤ p) (hpr : p ≤ r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) r volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) r volume ≤
        ENNReal.ofReal
          ((4 * π) ^ (-(n : ℝ) / 2 * (p⁻¹.toReal - r⁻¹.toReal)) *
            t ^ (-(n : ℝ) / 2 * (p⁻¹.toReal - r⁻¹.toReal))) *
          eLpNorm g p volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) =
      (fun y => heatKernel n y t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    funext fun x => heatCauchy_eq_convolution g x t
  rw [heq]
  have hp_inv_le : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  have hr_inv_le_p : r⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpr
  have hp_inv_ne_top : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_inv_le
  have hr_inv_ne_top : r⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hp_inv_ne_top hr_inv_le_p
  let q : ℝ≥0∞ := (1 + r⁻¹ - p⁻¹)⁻¹
  have hsub_le_1 : 1 + r⁻¹ - p⁻¹ ≤ 1 := by
    rw [tsub_le_iff_right]
    gcongr
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.inv_le_inv.mpr hsub_le_1
  have hqinv : q⁻¹ = 1 + r⁻¹ - p⁻¹ := inv_inv _
  have hp_le_1r : p⁻¹ ≤ 1 + r⁻¹ := hp_inv_le.trans le_self_add
  have hpqr : 1 + r⁻¹ = q⁻¹ + p⁻¹ := by
    rw [hqinv, tsub_add_cancel_of_le hp_le_1r]
  have hΦ : MemLp (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) q volume :=
    memLp_heatKernel ht hq1
  obtain ⟨_, hmem, hbd⟩ := young_convolution_euclidean hq1 hp hpqr hΦ hg
  have hq_inv_ne_top : q⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [hqinv]; exact hsub_le_1)
  have hexp_eq : 1 - q⁻¹.toReal = p⁻¹.toReal - r⁻¹.toReal := by
    have hto := congrArg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add ENNReal.one_ne_top hr_inv_ne_top,
      ENNReal.toReal_add hq_inv_ne_top hp_inv_ne_top, ENNReal.toReal_one] at hto
    linarith
  have hΦ_bd : eLpNorm (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) q volume ≤
      ENNReal.ofReal
        ((4 * π) ^ (-(n : ℝ) / 2 * (p⁻¹.toReal - r⁻¹.toReal)) *
          t ^ (-(n : ℝ) / 2 * (p⁻¹.toReal - r⁻¹.toReal))) := by
    refine (eLpNorm_heatKernel_le ht hq1).trans_eq ?_
    rw [hexp_eq, Real.mul_rpow (by positivity) ht.le]
  exact ⟨hmem, hbd.trans (by gcongr)⟩

/-! ### Spatial differentiability and `L^p` gradient estimate -/

/-- Pointwise spatial Fréchet derivative of `heatCauchy g · t` for `g ∈ L^p(ℝⁿ)` (`1 ≤ p ≤ ∞`)
and `t > 0`: the gradient integral exists at every `x ∈ ℝⁿ` and equals the Fréchet derivative
of `z ↦ heatCauchy g z t` at `x`. -/
theorem hasFDerivAt_heatCauchy_of_memLp {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable
        (fun y : EuclideanSpace ℝ (Fin n) =>
          g y • fderiv ℝ (fun w => heatKernel n w t) (x₀ - y)) volume ∧
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => heatCauchy g z t)
        (∫ y : EuclideanSpace ℝ (Fin n),
          g y • fderiv ℝ (fun w => heatKernel n w t) (x₀ - y)) x₀ := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z y => heatKernel n (z - y) t * g y
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun z y => g y • fderiv ℝ (fun w => heatKernel n w t) (z - y)
  let C_dom : ℝ := 2 ^ (n : ℝ) * rexp (1 / (8 * t)) / √t
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => C_dom * (heatKernel n (x₀ - y) (4 * t) * ‖g y‖)
  have hF_meas : ∀ᶠ z in 𝓝 x₀, AEStronglyMeasurable (F z) volume := by
    refine Eventually.of_forall fun z => ?_
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (z - y) t) :=
      continuous_heatKernel.comp (continuous_const.sub continuous_id)
    exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := heatCauchy_integrable_of_memLp hp hg x₀ ht
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fun w => heatKernel n w t) (x₀ - y)) :=
      (continuous_fderiv_heatKernel ht).comp (continuous_const.sub continuous_id)
    exact hg.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have h_diff : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ z ∈ ball x₀ 1,
      HasFDerivAt (fun w => F w y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_id z).sub (hasFDerivAt_const y z) |>.congr_fderiv (by simp)
    have hΦ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => heatKernel n (w - y) t)
        (fderiv ℝ (fun w => heatKernel n w t) (z - y)) z := by
      have h1 := ((hasFDerivAt_heatKernel (z - y) ht).differentiableAt.hasFDerivAt).comp z hsub
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    have hmul := hΦ.mul_const (g y)
    exact hmul.congr_fderiv (by ext v; simp [F'])
  have h_bound : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ z ∈ ball x₀ 1,
      ‖F' z y‖ ≤ bound y := by
    refine Eventually.of_forall fun y z hz => ?_
    have hz_dist : ‖z - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖x₀ - y‖ ≤ ‖z - y‖ + 1 := by
      have h1 : x₀ - y = (z - y) - (z - x₀) := by abel
      calc ‖x₀ - y‖ = ‖(z - y) - (z - x₀)‖ := by rw [h1]
        _ ≤ ‖z - y‖ + ‖z - x₀‖ := norm_sub_le _ _
        _ ≤ ‖z - y‖ + 1 := by linarith
    have hsq_le : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖z - y‖ ^ 2 + 2 := by
      nlinarith [htri, norm_nonneg (x₀ - y), norm_nonneg (z - y), sq_nonneg (‖z - y‖ - 1)]
    have hexp_arg : -‖z - y‖ ^ 2 / (4 * (2 * t)) ≤
        1 / (8 * t) + -‖x₀ - y‖ ^ 2 / (4 * (4 * t)) := by
      have hden : 0 < 16 * t := by positivity
      rw [show -‖z - y‖ ^ 2 / (4 * (2 * t)) = -(2 * ‖z - y‖ ^ 2) / (16 * t) by ring,
        show 1 / (8 * t) + -‖x₀ - y‖ ^ 2 / (4 * (4 * t)) = (2 - ‖x₀ - y‖ ^ 2) / (16 * t) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have hexp_le : rexp (-‖z - y‖ ^ 2 / (4 * (2 * t))) ≤
        rexp (1 / (8 * t)) * rexp (-‖x₀ - y‖ ^ 2 / (4 * (4 * t))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_arg
    have h4pt_eq : (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) =
        2 ^ ((n : ℝ) / 2) * (4 * π * (4 * t)) ^ (-(n : ℝ) / 2) := by
      have hmul : 4 * π * (4 * t) = 2 * (4 * π * (2 * t)) := by ring
      rw [hmul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2)
        (by positivity : (0 : ℝ) ≤ 4 * π * (2 * t)),
        ← mul_assoc (2 ^ ((n : ℝ) / 2)),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    have hΦ_le : heatKernel n (z - y) (2 * t) ≤
        2 ^ ((n : ℝ) / 2) * rexp (1 / (8 * t)) * heatKernel n (x₀ - y) (4 * t) := by
      unfold heatKernel
      calc (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) * rexp (-‖z - y‖ ^ 2 / (4 * (2 * t)))
          ≤ (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) *
              (rexp (1 / (8 * t)) * rexp (-‖x₀ - y‖ ^ 2 / (4 * (4 * t)))) := by
            gcongr
        _ = 2 ^ ((n : ℝ) / 2) * rexp (1 / (8 * t)) *
              ((4 * π * (4 * t)) ^ (-(n : ℝ) / 2) * rexp (-‖x₀ - y‖ ^ 2 / (4 * (4 * t)))) := by
            rw [h4pt_eq]
            ring
    have hpow_2 : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (n : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      congr 1
      ring
    calc ‖F' z y‖
        = ‖g y‖ * ‖fderiv ℝ (fun w => heatKernel n w t) (z - y)‖ := norm_smul _ _
      _ ≤ ‖g y‖ * ((2 ^ ((n : ℝ) / 2) / √t) * heatKernel n (z - y) (2 * t)) :=
          mul_le_mul_of_nonneg_left (norm_fderiv_heatKernel_le (z - y) ht) (norm_nonneg _)
      _ ≤ ‖g y‖ * ((2 ^ ((n : ℝ) / 2) / √t) *
            (2 ^ ((n : ℝ) / 2) * rexp (1 / (8 * t)) * heatKernel n (x₀ - y) (4 * t))) := by
          gcongr
      _ = bound y := by
          dsimp only [bound, C_dom]
          rw [← hpow_2]
          ring
  have hbound_int : Integrable bound volume := by
    have hnorm_mem : MemLp (fun y => ‖g y‖) p volume := hg.norm
    exact (heatCauchy_integrable_of_memLp hp hnorm_mem x₀ (by positivity : 0 < 4 * t)).const_mul
      C_dom
  have hF'_int : Integrable (F' x₀) volume :=
    hbound_int.mono' hF'_meas (h_bound.mono fun y hy => hy x₀ (mem_ball_self one_pos))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact ⟨hF'_int, hderiv⟩

/-- **`L^p` gradient estimate for the heat Cauchy problem**: for all `1 ≤ p ≤ ∞`, `g ∈ L^p(ℝⁿ)`,
and `t > 0`, `heatCauchy g · t` is Fréchet differentiable everywhere on `ℝⁿ`, its spatial gradient
lies in `L^p(ℝⁿ; (ℝⁿ →L[ℝ] ℝ))`, and
`‖D_x (heatCauchy g · t)‖_{L^p} ≤ (2^{n/2} / √t) ‖g‖_{L^p}`. -/
theorem heatCauchy_fderiv_Lp_bound {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume) {t : ℝ} (ht : 0 < t) :
    (∀ x : EuclideanSpace ℝ (Fin n),
        DifferentiableAt ℝ (fun z => heatCauchy g z t) x) ∧
      MemLp (fun x : EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fun z => heatCauchy g z t) x) p volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fun z => heatCauchy g z t) x) p volume ≤
        ENNReal.ofReal (2 ^ ((n : ℝ) / 2) / √t) * eLpNorm g p volume := by
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ (fun z => heatCauchy g z t) x :=
    fun x => (hasFDerivAt_heatCauchy_of_memLp hp hg x ht).2.differentiableAt
  let k : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun w => fderiv ℝ (fun z => heatKernel n z t) w
  have hfderiv_eq : (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun z => heatCauchy g z t) x) =
      g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k := by
    ext x v
    rw [(hasFDerivAt_heatCauchy_of_memLp hp hg x ht).2.fderiv]
    rfl
  have hk_mem : MemLp k 1 volume :=
    (memLp_one_iff_integrable).mpr (integrable_fderiv_heatKernel ht)
  have hpqr : (1 : ℝ≥0∞) + p⁻¹ = p⁻¹ + (1 : ℝ≥0∞)⁻¹ := by simp [add_comm]
  obtain ⟨_, hmem, hbd⟩ := young_convolution_euclidean hp le_rfl hpqr hg hk_mem
  rw [← hfderiv_eq] at hmem hbd
  have hbd' : eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun z => heatCauchy g z t) x) p volume ≤
      ENNReal.ofReal (2 ^ ((n : ℝ) / 2) / √t) * eLpNorm g p volume := by
    calc eLpNorm (fun x => fderiv ℝ (fun z => heatCauchy g z t) x) p volume
        ≤ eLpNorm g p volume * eLpNorm k 1 volume := hbd
      _ ≤ eLpNorm g p volume * ENNReal.ofReal (2 ^ ((n : ℝ) / 2) / √t) := by
          gcongr
          exact eLpNorm_fderiv_heatKernel_one_le ht
      _ = ENNReal.ofReal (2 ^ ((n : ℝ) / 2) / √t) * eLpNorm g p volume := mul_comm _ _
  exact ⟨hdiff, hmem, hbd'⟩

end PDEBase.Parabolic
