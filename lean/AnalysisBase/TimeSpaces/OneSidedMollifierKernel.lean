/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Lp.Young
import AnalysisBase.Sobolev.CylinderSmoothing

/-! # One-sided time kernels and mollification of Banach-valued functions on `(0, T)`

A smooth nonnegative probability kernel `ψ` supported in `(0, 1)`, its rescalings `ψ_ρ` (support in
`(0, ρ)`) and reflections `ψ̌_ρ` (support in `(-ρ, 0)`); the forward and backward time
mollifications
of the zero extension of a function on `(0, T)`; their smoothness and time derivative, bilinear
adjointness, and support preservation for test functions vanishing near `T` or near `0`. -/

open MeasureTheory Set Filter Topology Function ContinuousLinearMap Metric
open scoped ENNReal ContDiff Convolution Topology
open AnalysisBase.Domains AnalysisBase.Sobolev AnalysisBase.Sobolev.Cylinder AnalysisBase.Lp

namespace AnalysisBase.TimeSpaces.OneSidedMollifier

noncomputable section

/-! ### Normalized smooth kernels supported in `(0, 1)` and their rescalings -/

/-- A smooth nonnegative time mollifier kernel on `ℝ` of unit mass with topological support
contained in `(0, 1)`. -/
structure OneSidedTimeKernel where
  toFun : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  nonneg : ∀ t, 0 ≤ toFun t
  integral_eq_one : ∫ t, toFun t = 1
  tsupport_subset : tsupport toFun ⊆ Ioo 0 1

instance : CoeFun OneSidedTimeKernel (fun _ => ℝ → ℝ) := ⟨OneSidedTimeKernel.toFun⟩

private def stdOneSidedBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Standard normalized smooth kernel supported in `[1/4, 3/4] ⊂ (0, 1)`. -/
def standardOneSidedTimeKernel : OneSidedTimeKernel where
  toFun := stdOneSidedBump.normed volume
  contDiff := stdOneSidedBump.contDiff_normed
  nonneg := stdOneSidedBump.nonneg_normed
  integral_eq_one := stdOneSidedBump.integral_normed
  tsupport_subset := by
    rw [stdOneSidedBump.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp [stdOneSidedBump] at ht
    exact ⟨by linarith, by linarith⟩

/-- A `OneSidedTimeKernel` has compact support on `ℝ`. -/
theorem OneSidedTimeKernel.hasCompactSupport (ψ : OneSidedTimeKernel) : HasCompactSupport ψ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (ψ.tsupport_subset.trans Ioo_subset_Icc_self)

/-- Any `OneSidedTimeKernel` has topological support inside a compact subinterval `[a, b]` of
`(0, 1)`. -/
theorem OneSidedTimeKernel.exists_tsupport_subset_Icc (ψ : OneSidedTimeKernel) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ tsupport ψ ⊆ Icc a b := by
  have hne : (tsupport (ψ : ℝ → ℝ)).Nonempty := by
    by_contra h
    have hzero : (ψ : ℝ → ℝ) = 0 :=
      funext fun t => by_contra fun ht => h ⟨t, subset_tsupport _ ht⟩
    simpa [hzero] using ψ.integral_eq_one
  obtain ⟨a, ha_mem, ha_min⟩ :=
    ψ.hasCompactSupport.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b, hb_mem, hb_max⟩ :=
    ψ.hasCompactSupport.exists_isMaxOn hne continuous_id.continuousOn
  exact ⟨a, b, (ψ.tsupport_subset ha_mem).1, ha_min hb_mem, (ψ.tsupport_subset hb_mem).2,
    fun t ht => ⟨ha_min ht, hb_max ht⟩⟩

/-- Forward time mollifier kernel `ψ_ρ(t) = ρ⁻¹ ψ(t / ρ)` at scale `ρ`. -/
def OneSidedTimeKernel.scaled (ψ : OneSidedTimeKernel) (ρ t : ℝ) : ℝ :=
  ρ⁻¹ * ψ (t / ρ)

/-- Reflected (backward) time mollifier kernel `ψ̌_ρ(t) = ψ_ρ(-t)` at scale `ρ`. -/
def OneSidedTimeKernel.reflected (ψ : OneSidedTimeKernel) (ρ t : ℝ) : ℝ :=
  ψ.scaled ρ (-t)

/-- `ψ_ρ` is smooth of class `C^∞`. -/
theorem OneSidedTimeKernel.scaled_contDiff (ψ : OneSidedTimeKernel) (ρ : ℝ) :
    ContDiff ℝ ∞ (ψ.scaled ρ) :=
  contDiff_const.mul (ψ.contDiff.comp (contDiff_id.div_const ρ))

/-- `ψ̌_ρ` is smooth of class `C^∞`. -/
theorem OneSidedTimeKernel.reflected_contDiff (ψ : OneSidedTimeKernel) (ρ : ℝ) :
    ContDiff ℝ ∞ (ψ.reflected ρ) :=
  (ψ.scaled_contDiff ρ).comp contDiff_neg

/-- `ψ_ρ` is nonnegative for `ρ > 0`. -/
theorem OneSidedTimeKernel.scaled_nonneg (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    0 ≤ ψ.scaled ρ t :=
  mul_nonneg (inv_nonneg.mpr hρ.le) (ψ.nonneg _)

/-- `ψ̌_ρ` is nonnegative for `ρ > 0`. -/
theorem OneSidedTimeKernel.reflected_nonneg (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) : 0 ≤ ψ.reflected ρ t :=
  ψ.scaled_nonneg hρ (-t)

/-- For `ρ > 0`, `ψ_ρ` has topological support inside `(0, ρ)`. -/
theorem OneSidedTimeKernel.tsupport_scaled_subset (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : tsupport (ψ.scaled ρ) ⊆ Ioo 0 ρ := by
  have hcl : IsClosed ((fun t => t / ρ) ⁻¹' tsupport (ψ : ℝ → ℝ)) :=
    (isClosed_tsupport (ψ : ℝ → ℝ)).preimage (continuous_id.div_const ρ)
  have hsupp : Function.support (ψ.scaled ρ) ⊆ (fun t => t / ρ) ⁻¹' tsupport (ψ : ℝ → ℝ) := by
    intro t ht
    by_contra hnot
    have h0 : ψ (t / ρ) = 0 := by_contra fun hne => hnot (subset_tsupport _ hne)
    exact ht (by simp [OneSidedTimeKernel.scaled, h0])
  refine (closure_minimal hsupp hcl).trans fun t ht => ?_
  have hmem := ψ.tsupport_subset ht
  exact ⟨(div_pos_iff_of_pos_right hρ).mp hmem.1, (div_lt_one hρ).mp hmem.2⟩

/-- For `ρ > 0`, `ψ̌_ρ` has topological support inside `(-ρ, 0)`. -/
theorem OneSidedTimeKernel.tsupport_reflected_subset (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : tsupport (ψ.reflected ρ) ⊆ Ioo (-ρ) 0 := by
  refine (tsupport_comp_subset_preimage (ψ.scaled ρ) continuous_neg).trans fun t ht => ?_
  have hmem := ψ.tsupport_scaled_subset hρ ht
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- For `ρ > 0`, `ψ_ρ` has compact support. -/
theorem OneSidedTimeKernel.hasCompactSupport_scaled (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : HasCompactSupport (ψ.scaled ρ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((ψ.tsupport_scaled_subset hρ).trans Ioo_subset_Icc_self)

/-- For `ρ > 0`, `ψ̌_ρ` has compact support. -/
theorem OneSidedTimeKernel.hasCompactSupport_reflected (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : HasCompactSupport (ψ.reflected ρ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((ψ.tsupport_reflected_subset hρ).trans Ioo_subset_Icc_self)

/-- For `ρ > 0`, `∫ ψ_ρ = 1`. -/
theorem OneSidedTimeKernel.integral_scaled (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t, ψ.scaled ρ t = 1 := by
  unfold OneSidedTimeKernel.scaled
  rw [integral_const_mul, Measure.integral_comp_div (ψ : ℝ → ℝ) ρ, smul_eq_mul, abs_of_pos hρ,
    ψ.integral_eq_one, mul_one, inv_mul_cancel₀ hρ.ne']

/-- For `ρ > 0`, `∫ ψ̌_ρ = 1`. -/
theorem OneSidedTimeKernel.integral_reflected (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t, ψ.reflected ρ t = 1 := by
  unfold OneSidedTimeKernel.reflected
  rw [integral_neg_eq_self (ψ.scaled ρ)]
  exact ψ.integral_scaled hρ

private theorem deriv_scaled_eq (ψ : OneSidedTimeKernel) (ρ t : ℝ) :
    deriv (ψ.scaled ρ) t = ρ⁻¹ * (deriv ψ (t / ρ) * ρ⁻¹) := by
  have h1 : HasDerivAt (fun s : ℝ => s / ρ) ρ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ρ⁻¹
  have h2 : HasDerivAt (ψ : ℝ → ℝ) (deriv ψ (t / ρ)) (t / ρ) :=
    (ψ.contDiff.differentiable (by simp) _).hasDerivAt
  change deriv (fun y => ρ⁻¹ * ψ (y / ρ)) t = _
  exact ((h2.comp t h1).const_mul ρ⁻¹).deriv

/-- For `ρ > 0`, `∫ |ψ_ρ'| = (∫ |ψ'|) / ρ`. -/
theorem OneSidedTimeKernel.integral_abs_deriv_scaled (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : ∫ t, |deriv (ψ.scaled ρ) t| = (∫ t, |deriv ψ t|) / ρ := by
  have h_eq : (fun t => |deriv (ψ.scaled ρ) t|) = fun t => (ρ⁻¹ * ρ⁻¹) * |deriv ψ (t / ρ)| := by
    ext t
    rw [deriv_scaled_eq]
    simp only [abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ.le)]
    ring
  rw [h_eq, integral_const_mul]
  change (ρ⁻¹ * ρ⁻¹) * ∫ t : ℝ, |deriv ψ (t / ρ)| = _
  rw [Measure.integral_comp_div (fun y => |deriv ψ y|) ρ, smul_eq_mul, abs_of_pos hρ]
  field_simp [hρ.ne']

/-- For `ρ > 0`, `∫ |ψ̌_ρ'| = (∫ |ψ'|) / ρ`. -/
theorem OneSidedTimeKernel.integral_abs_deriv_reflected (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) : ∫ t, |deriv (ψ.reflected ρ) t| = (∫ t, |deriv ψ t|) / ρ := by
  have h_eq : (fun t => |deriv (ψ.reflected ρ) t|) = fun t => |deriv (ψ.scaled ρ) (-t)| := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (ψ.scaled ρ) (deriv (ψ.scaled ρ) (-t)) (-t) :=
      ((ψ.scaled_contDiff ρ).differentiable (by simp) _).hasDerivAt
    have hd : deriv (ψ.reflected ρ) t = -deriv (ψ.scaled ρ) (-t) := by
      change deriv ((ψ.scaled ρ) ∘ Neg.neg) t = _
      simpa using (h2.comp t h1).deriv
    rw [hd, abs_neg]
  rw [h_eq]
  change ∫ t : ℝ, |deriv (ψ.scaled ρ) (-t)| = _
  rw [integral_neg_eq_self (fun t => |deriv (ψ.scaled ρ) t|)]
  exact ψ.integral_abs_deriv_scaled hρ

/-! ### Zero-extension and one-sided time mollifiers for Banach-valued functions -/

/-- Extension of `f : ℝ → E` by zero outside the open interval `(0, T)`. -/
def zeroExtendTime {E : Type*} [Zero E] (T : ℝ) (f : ℝ → E) : ℝ → E :=
  (Ioo 0 T).indicator f

/-- Forward one-sided time mollification `ψ_ρ ⋆ₜ (zeroExtendTime T f)`. -/
def forwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) (ρ T : ℝ) (f : ℝ → E) : ℝ → E :=
  (ψ.scaled ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (zeroExtendTime T f)

/-- Backward one-sided time mollification `ψ̌_ρ ⋆ₜ (zeroExtendTime T f)`. -/
def backwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) (ρ T : ℝ) (f : ℝ → E) : ℝ → E :=
  (ψ.reflected ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (zeroExtendTime T f)

private lemma integrable_zeroExtendTime {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} (hf : Integrable f (volume.restrict (Ioo 0 T))) :
    Integrable (zeroExtendTime T f) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr hf

namespace Helpers

/-- The convolution of a kernel with the zero extension of `f` at `t` is the integral of
`k (t - s) • f s` over `(0, T)`. -/
lemma conv_zeroExtendTime_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ → ℝ) (T : ℝ) (f : ℝ → E) (t : ℝ) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) t =
      ∫ s in Ioo 0 T, k (t - s) • f s := by
  unfold convolution zeroExtendTime
  simp_rw [ContinuousLinearMap.lsmul_apply]
  have hsub := integral_sub_left_eq_self (fun s => k (t - s) • (Ioo 0 T).indicator f s) volume t
  simp only [sub_sub_cancel] at hsub
  rw [hsub, show (fun s => k (t - s) • (Ioo 0 T).indicator f s) =
    (Ioo 0 T).indicator (fun s => k (t - s) • f s) from by
      ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [hs],
    integral_indicator measurableSet_Ioo]

end Helpers

open Helpers

namespace Helpers

/-- The zero extension of `f` outside `(0, T)` is in `L^p(ℝ)` iff `f` is in `L^p((0, T))`. -/
lemma memLp_zeroExtendTime_iff {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {p : ℝ≥0∞} {f : ℝ → E} :
    MemLp (zeroExtendTime T f) p volume ↔ MemLp f p (volume.restrict (Ioo 0 T)) :=
  memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet

end Helpers

namespace Helpers

/-- The `L^p(ℝ)` seminorm of the zero extension of `f` equals the `L^p((0, T))` seminorm of `f`. -/
lemma eLpNorm_zeroExtendTime {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {p : ℝ≥0∞} {f : ℝ → E} :
    eLpNorm (zeroExtendTime T f) p volume = eLpNorm f p (volume.restrict (Ioo 0 T)) :=
  eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet

end Helpers

namespace Helpers

/-- A continuous compactly supported kernel is in `L^1`, with `L^1` seminorm equal to `∫ |k|`. -/
lemma memLp_one_compact_cont {k : ℝ → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    MemLp k 1 volume ∧ eLpNorm k 1 volume = ENNReal.ofReal (∫ t, |k t|) := by
  have hint : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have hmem : MemLp k 1 volume := (memLp_one_iff_integrable).mpr hint
  have heq : eLpNorm k 1 volume = ENNReal.ofReal (∫ t, |k t|) := by
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint]
    simp [Real.norm_eq_abs]
  exact ⟨hmem, heq⟩

end Helpers

/-- Forward mollification `ψ_ρ ⋆ₜ f̃` is `C^∞` on `ℝ` for every integrable `f` on `(0, T)`. -/
theorem contDiff_forwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) {f : ℝ → E}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) :
    ContDiff ℝ ∞ (forwardTimeMollify ψ ρ T f) :=
  (ψ.hasCompactSupport_scaled hρ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (ψ.scaled_contDiff ρ) (integrable_zeroExtendTime hf).locallyIntegrable

/-- Backward mollification `ψ̌_ρ ⋆ₜ f̃` is `C^∞` on `ℝ` for every integrable `f` on `(0, T)`. -/
theorem contDiff_backwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) {f : ℝ → E}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) :
    ContDiff ℝ ∞ (backwardTimeMollify ψ ρ T f) :=
  (ψ.hasCompactSupport_reflected hρ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (ψ.reflected_contDiff ρ) (integrable_zeroExtendTime hf).locallyIntegrable

/-- The time derivative of `forwardTimeMollify` is convolution with `(ψ_ρ)'`. -/
theorem hasDerivAt_forwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) {f : ℝ → E}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) (t : ℝ) :
    HasDerivAt (forwardTimeMollify ψ ρ T f)
      ((deriv (ψ.scaled ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) t) t :=
  (ψ.hasCompactSupport_scaled hρ).hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ψ.scaled_contDiff ρ).of_le (by simp)) (integrable_zeroExtendTime hf).locallyIntegrable t

/-- The time derivative of `backwardTimeMollify` is convolution with `(ψ̌_ρ)'`. -/
theorem hasDerivAt_backwardTimeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) {f : ℝ → E}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) (t : ℝ) :
    HasDerivAt (backwardTimeMollify ψ ρ T f)
      ((deriv (ψ.reflected ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) t)
      t :=
  (ψ.hasCompactSupport_reflected hρ).hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ψ.reflected_contDiff ρ).of_le (by simp))
    (integrable_zeroExtendTime hf).locallyIntegrable t

/-- Adjointness of `ψ_ρ ⋆ₜ ·` and `ψ̌_ρ ⋆ₜ ·` on `(0, T)` for any bounded bilinear pairing `B`. -/
theorem integral_bilinear_forwardTimeMollify_eq {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G)
    (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) {f : ℝ → E} {g : ℝ → F}
    (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hg : Integrable g (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, B (forwardTimeMollify ψ ρ T f t) (g t) =
      ∫ s in Ioo 0 T, B (f s) (backwardTimeMollify ψ ρ T g s) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  obtain ⟨M, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ)).exists_bound_of_continuousOn
    (ψ.scaled_contDiff ρ).continuous.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM : ∀ u : ℝ, |ψ.scaled ρ u| ≤ M₀ := fun u => by
    by_cases hu : u ∈ Icc 0 ρ
    · exact (hM₀ u hu).trans (le_max_left _ _)
    · have h0 : ψ.scaled ρ u = 0 := by
        by_contra hne
        exact hu (Ioo_subset_Icc_self (ψ.tsupport_scaled_subset hρ (subset_tsupport _ hne)))
      simp [h0, hM₀_nn]
  have hB_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => B (f p.2) (g p.1)) (μT.prod μT) :=
    B.continuous₂.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).prodMk
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hk_cont : Continuous (fun p : ℝ × ℝ => ψ.scaled ρ (p.1 - p.2)) :=
    (ψ.scaled_contDiff ρ).continuous.comp (continuous_fst.sub continuous_snd)
  have h_prod_int : Integrable (fun p : ℝ × ℝ => ψ.scaled ρ (p.1 - p.2) • B (f p.2) (g p.1))
      (μT.prod μT) := by
    refine Integrable.mono' (((hg.norm.mul_prod hf.norm).const_mul ‖B‖).const_mul M₀)
      (hk_cont.aestronglyMeasurable.smul hB_meas) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |ψ.scaled ρ (p.1 - p.2)| * ‖B (f p.2) (g p.1)‖
          ≤ M₀ * (‖B‖ * (‖f p.2‖ * ‖g p.1‖)) :=
            mul_le_mul (hM _) ((B.le_opNorm₂ (f p.2) (g p.1)).trans_eq (by ring))
              (norm_nonneg _) hM₀_nn
      _ = M₀ * (‖B‖ * (‖g p.1‖ * ‖f p.2‖)) := by ring
  have hL_pt : ∀ t, B (forwardTimeMollify ψ ρ T f t) (g t) =
      ∫ s in Ioo 0 T, ψ.scaled ρ (t - s) • B (f s) (g t) := fun t => by
    have h_int_t : Integrable (fun s => ψ.scaled ρ (t - s) • f s) μT :=
      Integrable.mono' (hf.norm.const_mul M₀)
        (((ψ.scaled_contDiff ρ).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    unfold forwardTimeMollify
    rw [conv_zeroExtendTime_eq]
    change (B.flip (g t)) (∫ s in Ioo 0 T, ψ.scaled ρ (t - s) • f s) = _
    rw [← (B.flip (g t)).integral_comp_comm h_int_t]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [map_smul])
  have hR_pt : ∀ s, B (f s) (backwardTimeMollify ψ ρ T g s) =
      ∫ t in Ioo 0 T, ψ.scaled ρ (t - s) • B (f s) (g t) := fun s => by
    have h_int_s : Integrable (fun t => ψ.reflected ρ (s - t) • g t) μT :=
      Integrable.mono' (hg.norm.const_mul M₀)
        (((ψ.reflected_contDiff ρ).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hg.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          have hM_ref : |ψ.reflected ρ (s - t)| ≤ M₀ := by
            simpa [OneSidedTimeKernel.reflected] using hM (-(s - t))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hM_ref (norm_nonneg _))
    unfold backwardTimeMollify
    rw [conv_zeroExtendTime_eq, ← (B (f s)).integral_comp_comm h_int_s]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp [OneSidedTimeKernel.reflected, map_smul])
  calc
    ∫ t in Ioo 0 T, B (forwardTimeMollify ψ ρ T f t) (g t)
        = ∫ t in Ioo 0 T, ∫ s in Ioo 0 T, ψ.scaled ρ (t - s) • B (f s) (g t) :=
          setIntegral_congr_fun measurableSet_Ioo fun t _ => hL_pt t
    _ = ∫ s in Ioo 0 T, ∫ t in Ioo 0 T, ψ.scaled ρ (t - s) • B (f s) (g t) :=
          integral_integral_swap h_prod_int
    _ = ∫ s in Ioo 0 T, B (f s) (backwardTimeMollify ψ ρ T g s) :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ => (hR_pt s).symm

/-- Scalar `L²` adjointness of `ψ_ρ ⋆ₜ ·` and `ψ̌_ρ ⋆ₜ ·` on `(0, T)`. -/
theorem integral_forwardTimeMollify_mul_eq (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ)
    (T : ℝ) {f g : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hg : Integrable g (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, forwardTimeMollify ψ ρ T f t * g t =
      ∫ s in Ioo 0 T, f s * backwardTimeMollify ψ ρ T g s :=
  integral_bilinear_forwardTimeMollify_eq (ContinuousLinearMap.mul ℝ ℝ) ψ hρ T hf hg

/-! ### Support preservation for forward and backward time mollifications -/

private lemma tsupport_subset_Icc_of_vanish {E : Type*} [Zero E] {g : ℝ → E} {u v : ℝ}
    (h : ∀ t ∉ Icc u v, g t = 0) : HasCompactSupport g ∧ tsupport g ⊆ Icc u v := by
  have hts : tsupport g ⊆ Icc u v :=
    closure_minimal (fun t ht => by by_contra hnot; exact ht (h t hnot)) isClosed_Icc
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts, hts⟩

/-- For `tsupport ψ ⊆ Icc a b` (`a > 0`), `forwardTimeMollify ψ ρ T f` vanishes for `t ≤ a * ρ`. -/
theorem forwardTimeMollify_eq_zero_of_le (ψ : OneSidedTimeKernel) {a b ρ : ℝ}
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Icc a b) (hρ : 0 < ρ) (T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {t : ℝ} (ht : t ≤ a * ρ) : forwardTimeMollify ψ ρ T f t = 0 := by
  rw [forwardTimeMollify, conv_zeroExtendTime_eq]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hzero : ψ ((t - s) / ρ) = 0 := by
    by_contra hne
    exact not_lt.mpr (hsupp (subset_tsupport _ hne)).1 ((div_lt_iff₀ hρ).mpr (by linarith [hs.1]))
  simp [OneSidedTimeKernel.scaled, hzero]

/-- For `tsupport ψ ⊆ Icc a b` (`a > 0`), `backwardTimeMollify ψ ρ T f` vanishes for
`T - a * ρ ≤ t`. -/
theorem backwardTimeMollify_eq_zero_of_ge (ψ : OneSidedTimeKernel) {a b ρ : ℝ}
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Icc a b) (hρ : 0 < ρ) (T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {t : ℝ} (ht : T - a * ρ ≤ t) : backwardTimeMollify ψ ρ T f t = 0 := by
  rw [backwardTimeMollify, conv_zeroExtendTime_eq]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hzero : ψ ((s - t) / ρ) = 0 := by
    by_contra hne
    exact not_lt.mpr (hsupp (subset_tsupport _ hne)).1 ((div_lt_iff₀ hρ).mpr (by linarith [hs.2]))
  simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]

/-- If `f` vanishes on `[c, T)` (`c < T`), then for `0 < ρ < T - c`, `forwardTimeMollify ψ ρ T f`
is compactly supported strictly inside `(0, T)`. -/
theorem tsupport_forwardTimeMollify_subset_Ioo_of_vanishes_near_T (ψ : OneSidedTimeKernel)
    {c T ρ : ℝ} (hρ : 0 < ρ) (hρT : ρ < T - c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ t ∈ Ico c T, f t = 0) :
    HasCompactSupport (forwardTimeMollify ψ ρ T f) ∧
      tsupport (forwardTimeMollify ψ ρ T f) ⊆ Ioo 0 T := by
  obtain ⟨a, b, ha, _, hb, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  have h_res := tsupport_subset_Icc_of_vanish (g := forwardTimeMollify ψ ρ T f) (u := a * ρ)
    (v := c + b * ρ) fun t ht => by
    rcases not_and_or.mp ht with hlt | hgt
    · exact forwardTimeMollify_eq_zero_of_le ψ hsupp hρ T (le_of_not_ge hlt)
    · have hge : c + b * ρ ≤ t := le_of_not_ge hgt
      rw [forwardTimeMollify, conv_zeroExtendTime_eq]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      by_cases hsc : s < c
      · have hzero : ψ ((t - s) / ρ) = 0 := by
          by_contra hne
          exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2 ((lt_div_iff₀ hρ).mpr (by linarith))
        simp [OneSidedTimeKernel.scaled, hzero]
      · rw [hf s ⟨not_lt.mp hsc, hs.2⟩, smul_zero]
  exact ⟨h_res.1, h_res.2.trans fun t ht => ⟨lt_of_lt_of_le (mul_pos ha hρ) ht.1,
    lt_of_le_of_lt ht.2 (by have : b * ρ < 1 * ρ := mul_lt_mul_of_pos_right hb hρ; linarith)⟩⟩

/-- If `f` vanishes on `[c, T)` (`c < T`), then for every `ρ > 0`, `backwardTimeMollify ψ ρ T f`
vanishes on `[c, ∞)` (hence near `T`), is compactly supported on `ℝ`, and its topological support
lies strictly below `T`. -/
theorem backwardTimeMollify_vanishes_near_T (ψ : OneSidedTimeKernel) {c T ρ : ℝ}
    (hcT : c < T) (hρ : 0 < ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t ∈ Ico c T, f t = 0) :
    (∀ t, c ≤ t → backwardTimeMollify ψ ρ T f t = 0) ∧
      HasCompactSupport (backwardTimeMollify ψ ρ T f) ∧
      tsupport (backwardTimeMollify ψ ρ T f) ⊆ Iio T := by
  obtain ⟨_, b, _, _, _, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  have hvan : ∀ t, c ≤ t → backwardTimeMollify ψ ρ T f t = 0 := fun t ht => by
    unfold backwardTimeMollify
    rw [conv_zeroExtendTime_eq]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    by_cases hts : t < s
    · rw [hf s ⟨le_trans ht hts.le, hs.2⟩, smul_zero]
    · have hzero : ψ ((s - t) / ρ) = 0 := by
        by_contra hne
        have hpos := (ψ.tsupport_subset (subset_tsupport _ hne)).1
        exact hts (by linarith [(div_pos_iff_of_pos_right hρ).mp hpos])
      simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]
  have h_res := tsupport_subset_Icc_of_vanish (g := backwardTimeMollify ψ ρ T f) (u := -(b * ρ))
    (v := (c + T) / 2) fun t ht => by
    rcases not_and_or.mp ht with h1 | h2
    · have hle : t ≤ -(b * ρ) := le_of_not_ge h1
      unfold backwardTimeMollify
      rw [conv_zeroExtendTime_eq]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hzero : ψ ((s - t) / ρ) = 0 := by
        by_contra hne
        exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2
          ((lt_div_iff₀ hρ).mpr (by linarith [hs.1]))
      simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]
    · exact hvan t (by linarith [not_le.mp h2])
  exact ⟨hvan, h_res.1, h_res.2.trans fun t ht => lt_of_le_of_lt ht.2 (by linarith)⟩

/-- Symmetric support preservation for `f` supported away from `t = 0`: if `0 < c` and `f`
vanishes on `(0, c]`, then for `0 < ρ < c`, `backwardTimeMollify ψ ρ T f` is compactly supported
strictly inside `(0, T)`. -/
theorem tsupport_backwardTimeMollify_subset_Ioo_of_vanishes_near_zero (ψ : OneSidedTimeKernel)
    {c T ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ < c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ t ∈ Ioc 0 c, f t = 0) :
    HasCompactSupport (backwardTimeMollify ψ ρ T f) ∧
      tsupport (backwardTimeMollify ψ ρ T f) ⊆ Ioo 0 T := by
  obtain ⟨a, b, ha, _, hb, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  have h_res := tsupport_subset_Icc_of_vanish (g := backwardTimeMollify ψ ρ T f)
    (u := c - b * ρ) (v := T - a * ρ) fun t ht => by
      rcases not_and_or.mp ht with hlt | hgt
      · have hle : t ≤ c - b * ρ := le_of_not_ge hlt
        unfold backwardTimeMollify
        rw [conv_zeroExtendTime_eq]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        by_cases hsc : c < s
        · have hzero : ψ ((s - t) / ρ) = 0 := by
            by_contra hne
            exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2 ((lt_div_iff₀ hρ).mpr (by linarith))
          simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]
        · rw [hf s ⟨hs.1, not_lt.mp hsc⟩, smul_zero]
      · exact backwardTimeMollify_eq_zero_of_ge ψ hsupp hρ T (le_of_not_ge hgt)
  exact ⟨h_res.1, h_res.2.trans fun t ht =>
    ⟨lt_of_lt_of_le (by have : b * ρ < 1 * ρ := mul_lt_mul_of_pos_right hb hρ; linarith) ht.1,
      lt_of_le_of_lt ht.2 (by linarith [mul_pos ha hρ])⟩⟩

/-- Symmetric vanishing near `t = 0`: if `0 < c` and `f` vanishes on `(0, c]`, then for every
`ρ > 0`, `forwardTimeMollify ψ ρ T f` vanishes on `(-∞, c]`, has compact support on `ℝ`, and its
topological support lies in `(0, ∞)`. -/
theorem forwardTimeMollify_vanishes_near_zero (ψ : OneSidedTimeKernel) {c T ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t ∈ Ioc 0 c, f t = 0) :
    (∀ t, t ≤ c → forwardTimeMollify ψ ρ T f t = 0) ∧
      HasCompactSupport (forwardTimeMollify ψ ρ T f) ∧
      tsupport (forwardTimeMollify ψ ρ T f) ⊆ Ioi 0 := by
  obtain ⟨_, b, _, _, _, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  have hvan : ∀ t, t ≤ c → forwardTimeMollify ψ ρ T f t = 0 := fun t ht => by
    unfold forwardTimeMollify
    rw [conv_zeroExtendTime_eq]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    by_cases hst : s < t
    · rw [hf s ⟨hs.1, le_trans hst.le ht⟩, smul_zero]
    · have hzero : ψ ((t - s) / ρ) = 0 := by
        by_contra hne
        have hpos := (ψ.tsupport_subset (subset_tsupport _ hne)).1
        exact hst (by linarith [(div_pos_iff_of_pos_right hρ).mp hpos])
      simp [OneSidedTimeKernel.scaled, hzero]
  have h_res := tsupport_subset_Icc_of_vanish (g := forwardTimeMollify ψ ρ T f) (u := c / 2)
    (v := T + b * ρ) fun t ht => by
    rcases not_and_or.mp ht with h1 | h2
    · exact hvan t (by linarith [not_le.mp h1])
    · have hge : T + b * ρ ≤ t := le_of_not_ge h2
      unfold forwardTimeMollify
      rw [conv_zeroExtendTime_eq]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hzero : ψ ((t - s) / ρ) = 0 := by
        by_contra hne
        exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2
          ((lt_div_iff₀ hρ).mpr (by linarith [hs.2]))
      simp [OneSidedTimeKernel.scaled, hzero]
  exact ⟨hvan, h_res.1, h_res.2.trans fun t ht => lt_of_lt_of_le (half_pos hc) ht.1⟩

end

end AnalysisBase.TimeSpaces.OneSidedMollifier
