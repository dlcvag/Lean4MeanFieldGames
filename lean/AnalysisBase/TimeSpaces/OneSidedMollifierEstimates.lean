/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.OneSidedMollifierKernel

/-! # `L^p` estimates for one-sided time mollifiers on `(0, T)`

`L^p` contraction `‖ψ_ρ ⋆ₜ f̃‖_{L^p} ≤ ‖f‖_{L^p}`, the derivative estimate
`‖∂ₜ(ψ_ρ ⋆ₜ f̃)‖_{L^p} ≤ (∫ |ψ'| / ρ) ‖f‖_{L^p}`, and `L^p` convergence as `ρ → 0⁺` for
`1 ≤ p < ∞`, for the forward and backward mollifications. -/

open MeasureTheory Set Filter Topology Function ContinuousLinearMap Metric
open scoped ENNReal ContDiff Convolution Topology
open AnalysisBase.Domains AnalysisBase.Sobolev AnalysisBase.Sobolev.Cylinder AnalysisBase.Lp

namespace AnalysisBase.TimeSpaces.OneSidedMollifier

noncomputable section
open AnalysisBase.TimeSpaces.OneSidedMollifier.Helpers

/-! ### `L^p` bounds, `L^p` convergence, and derivative estimates for `E`-valued mollifiers -/

private lemma eLpNorm_conv_kernel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) p volume ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) p
        (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (∫ t, |k t|) * eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  obtain ⟨hk1, hk_norm⟩ := memLp_one_compact_cont hk hkc
  have hf_ext : MemLp (zeroExtendTime T f) p volume := memLp_zeroExtendTime_iff.mpr hf
  obtain ⟨_, hmem, hbd⟩ := young_convolution (p := 1) (q := p) (r := p)
    (le_refl _) hp (by simp) hk1 hf_ext
  rw [hk_norm, eLpNorm_zeroExtendTime] at hbd
  exact ⟨hmem, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hbd⟩

private lemma eLpNorm_timeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) (k : ℝ → ℝ) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hk_nn : ∀ t, 0 ≤ k t) (hk_int : ∫ t, k t = 1) :
    MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) p volume ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) p
        (volume.restrict (Ioo 0 T)) ≤ eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  have h := eLpNorm_conv_kernel_le hk hkc hp T hf
  have hnorm : ∫ t, |k t| = 1 := by
    rw [integral_congr_ae (Eventually.of_forall fun t => abs_of_nonneg (hk_nn t)), hk_int]
  rwa [hnorm, ENNReal.ofReal_one, one_mul] at h

/-- `L^p` contraction on `(0, T)` (`1 ≤ p ≤ ∞`) for `forwardTimeMollify`. -/
theorem eLpNorm_forwardTimeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (forwardTimeMollify ψ ρ T f) p volume ∧
      eLpNorm (forwardTimeMollify ψ ρ T f) p (volume.restrict (Ioo 0 T)) ≤
        eLpNorm f p (volume.restrict (Ioo 0 T)) :=
  eLpNorm_timeMollify_le hp T hf (ψ.scaled ρ) (ψ.scaled_contDiff ρ).continuous
    (ψ.hasCompactSupport_scaled hρ) (ψ.scaled_nonneg hρ) (ψ.integral_scaled hρ)

/-- `L^p` contraction on `(0, T)` (`1 ≤ p ≤ ∞`) for `backwardTimeMollify`. -/
theorem eLpNorm_backwardTimeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (backwardTimeMollify ψ ρ T f) p volume ∧
      eLpNorm (backwardTimeMollify ψ ρ T f) p (volume.restrict (Ioo 0 T)) ≤
        eLpNorm f p (volume.restrict (Ioo 0 T)) :=
  eLpNorm_timeMollify_le hp T hf (ψ.reflected ρ) (ψ.reflected_contDiff ρ).continuous
    (ψ.hasCompactSupport_reflected hρ) (ψ.reflected_nonneg hρ) (ψ.integral_reflected hρ)

private lemma eLpNorm_deriv_timeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) (moll : (ℝ → E) → ℝ → E) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hmoll : ∀ t, Integrable f (volume.restrict (Ioo 0 T)) →
      HasDerivAt (moll f) ((deriv k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        zeroExtendTime T f) t) t) :
    MemLp (deriv (moll f)) p volume ∧
      eLpNorm (deriv (moll f)) p (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (∫ t, |deriv k t|) * eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hf_int : Integrable f (volume.restrict (Ioo 0 T)) := hf.integrable hp
  have h := eLpNorm_conv_kernel_le (hk.continuous_deriv (by simp)) hkc.deriv hp T hf
  have h_eq : deriv (moll f) =
      deriv k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f :=
    funext fun t => (hmoll t hf_int).deriv
  rwa [← h_eq] at h

/-- Time-derivative `L^p` bound (`1 ≤ p ≤ ∞`) for `forwardTimeMollify`:
`‖∂ₜ(ψ_ρ ⋆ₜ f̃)‖_{L^p(0, T)} ≤ ((∫ |ψ'|) / ρ) ‖f‖_{L^p(0, T)}`. -/
theorem eLpNorm_deriv_forwardTimeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (deriv (forwardTimeMollify ψ ρ T f)) p volume ∧
      eLpNorm (deriv (forwardTimeMollify ψ ρ T f)) p (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal ((∫ t, |deriv ψ t|) / ρ) * eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  simpa [ψ.integral_abs_deriv_scaled hρ] using
    eLpNorm_deriv_timeMollify_le hp T hf (forwardTimeMollify ψ ρ T) (ψ.scaled ρ)
      (ψ.scaled_contDiff ρ) (ψ.hasCompactSupport_scaled hρ)
      fun t h_int => hasDerivAt_forwardTimeMollify ψ hρ T h_int t

/-- Time-derivative `L^p` bound (`1 ≤ p ≤ ∞`) for `backwardTimeMollify`:
`‖∂ₜ(ψ̌_ρ ⋆ₜ f̃)‖_{L^p(0, T)} ≤ ((∫ |ψ'|) / ρ) ‖f‖_{L^p(0, T)}`. -/
theorem eLpNorm_deriv_backwardTimeMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : OneSidedTimeKernel) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : ℝ) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (deriv (backwardTimeMollify ψ ρ T f)) p volume ∧
      eLpNorm (deriv (backwardTimeMollify ψ ρ T f)) p (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal ((∫ t, |deriv ψ t|) / ρ) * eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  simpa [ψ.integral_abs_deriv_reflected hρ] using
    eLpNorm_deriv_timeMollify_le hp T hf (backwardTimeMollify ψ ρ T) (ψ.reflected ρ)
      (ψ.reflected_contDiff ρ) (ψ.hasCompactSupport_reflected hρ)
      fun t h_int => hasDerivAt_backwardTimeMollify ψ hρ T h_int t

namespace Helpers

/-- For `1 ≤ p < ∞`, convolutions of `F ∈ L^p` with a family of continuous nonnegative unit-mass
kernels supported in `(-ρ, ρ)` converge to `F` in `L^p` as `ρ → 0⁺`. -/
lemma tendsto_eLpNorm_conv_kernel_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (K : ℝ → ℝ → ℝ) (hK_cont : ∀ ρ, 0 < ρ → Continuous (K ρ))
    (hK_supp : ∀ ρ, 0 < ρ → tsupport (K ρ) ⊆ Ioo (-ρ) ρ)
    (hK_nonneg : ∀ ρ, 0 < ρ → ∀ s, 0 ≤ K ρ s)
    (hK_int : ∀ ρ, 0 < ρ → ∫ s, K ρ s = 1)
    {F : ℝ → E} (hF : MemLp F p volume) :
    Tendsto (fun ρ => eLpNorm (fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t)
      p volume) (𝓝[>] 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_real : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  let trans : ℝ → C(ℝ, ℝ) := fun s => ⟨fun t => t - s, continuous_id.sub continuous_const⟩
  have htrans_cont : Continuous trans :=
    ContinuousMap.continuous_of_continuous_uncurry trans (continuous_snd.sub continuous_fst)
  have htrans_mp : ∀ s, MeasurePreserving (trans s) volume volume := fun s => by
    simpa [trans, sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)
  let G : Lp E p volume := hF.toLp F
  have hG_cont : Continuous (fun s : ℝ => Lp.compMeasurePreserving (trans s) (htrans_mp s) G) :=
    Continuous.compMeasurePreservingLp continuous_const htrans_cont htrans_mp hp_top
  have hG_zero : Lp.compMeasurePreserving (trans 0) (htrans_mp 0) G = G := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving G (htrans_mp 0)] with t ht
    simpa [trans] using ht
  have h_eLp_shift : ∀ s, eLpNorm (fun t => F (t - s) - F t) p volume =
      ENNReal.ofReal ‖Lp.compMeasurePreserving (trans s) (htrans_mp s) G - G‖ := fun s => by
    have hcoe : (⇑G ∘ ⇑(trans s)) =ᵐ[volume] fun t => F (t - s) :=
      (htrans_mp s).quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    have h1 : (fun t => F (t - s)) =ᵐ[volume]
        ⇑(Lp.compMeasurePreserving (trans s) (htrans_mp s) G) :=
      hcoe.symm.trans (Lp.coeFn_compMeasurePreserving G (htrans_mp s)).symm
    have hae : (fun t => F (t - s) - F t) =ᵐ[volume]
        ⇑(Lp.compMeasurePreserving (trans s) (htrans_mp s) G - G) :=
      (h1.sub hF.coeFn_toLp.symm).trans
        (Lp.coeFn_sub (Lp.compMeasurePreserving (trans s) (htrans_mp s) G) G).symm
    rw [eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let ε₀ : ℝ := if ε = ⊤ then 1 else min ε.toReal 1
  have hε₀_pos : 0 < ε₀ := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · simp [ε₀]
    · simpa [ε₀, hne] using lt_min (ENNReal.toReal_pos hε.ne' hne) one_pos
  have hε₀_le : ENNReal.ofReal ε₀ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · simp
    · simp [ε₀, hne]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := (0 : ℝ)))
    ε₀ hε₀_pos
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ρ ⟨hρ, hρδ⟩
  have hkc : HasCompactSupport (K ρ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((hK_supp ρ hρ).trans Ioo_subset_Icc_self)
  have hk_cont : Continuous (K ρ) := hK_cont ρ hρ
  have hk_int : Integrable (K ρ) volume := hk_cont.integrable_of_hasCompactSupport hkc
  let F₀ : ℝ → E := hF.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : F =ᵐ[volume] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  let ψM : ℝ → ℝ → ℝ≥0∞ := fun t s => ‖K ρ s‖ₑ * ‖F₀ (t - s) - F₀ t‖ₑ
  have hψM_meas : Measurable (Function.uncurry ψM) :=
    (hk_cont.comp continuous_snd).measurable.enorm.mul
      ((hF₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).sub
        (hF₀_sm.comp_measurable measurable_fst)).enorm
  have hex : ∀ t : ℝ, ConvolutionExistsAt (K ρ) F t (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_cont (hF.locallyIntegrable hp)
  have h_pt_enorm : ∀ᵐ t ∂volume,
      ‖(K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t‖ₑ ≤ ∫⁻ s, ψM t s := by
    filter_upwards [hF₀_ae] with t ht
    have h_sub_eq : (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t =
        ∫ s, K ρ s • (F (t - s) - F t) := by
      rw [convolution_def]
      conv_lhs => rhs; rw [show F t = ∫ s, K ρ s • F t by rw [integral_smul_const, hK_int ρ hρ,
        one_smul]]
      rw [← integral_sub (hex t).integrable (hk_int.smul_const (F t))]
      exact integral_congr_ae (Eventually.of_forall fun s => by simp [smul_sub])
    rw [h_sub_eq]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hF₀_ae]
      with s hs
    simp only [ψM, enorm_smul, hs, ht]
  obtain ⟨hk1, _⟩ := memLp_one_compact_cont hk_cont hkc
  have hconv_mem := (young_convolution (p := 1) (q := p) (r := p) (le_refl _) hp (by simp)
    hk1 hF).2.1
  have hmink :
      eLpNorm (fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t) p volume ≤
        ∫⁻ s, (∫⁻ t, ψM t s ^ p.toReal) ^ (1 / p.toReal) := by
    have haes : AEStronglyMeasurable
        (fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t) volume :=
      (hconv_mem.sub hF).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top haes]
    refine (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hp_pos.le)).trans
      (lintegral_Lp_lintegral_le hp_real hψM_meas)
    filter_upwards [h_pt_enorm] with t ht
    exact ENNReal.rpow_le_rpow ht hp_pos.le
  have h_eval_s : ∀ s : ℝ, (∫⁻ t, ψM t s ^ p.toReal) ^ (1 / p.toReal) =
      ENNReal.ofReal (K ρ s) * eLpNorm (fun t => F (t - s) - F t) p volume := fun s => by
    have h_congr : (fun t => ψM t s ^ p.toReal) =
        fun t => ‖K ρ s‖ₑ ^ p.toReal * ‖F₀ (t - s) - F₀ t‖ₑ ^ p.toReal :=
      funext fun t => ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    have hsm : StronglyMeasurable (fun t => F₀ (t - s) - F₀ t) :=
      (hF₀_sm.comp_measurable (measurable_id.sub measurable_const)).sub hF₀_sm
    rw [h_congr, lintegral_const_mul _ (hsm.enorm.pow_const p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (hK_nonneg ρ hρ s)]
    congr 1
    have hsub_mp : MeasurePreserving (fun t : ℝ => t - s) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)
    have hae_sub : (fun t => F (t - s) - F t) =ᵐ[volume] fun t => F₀ (t - s) - F₀ t :=
      EventuallyEq.sub (hsub_mp.quasiMeasurePreserving.ae_eq_comp hF₀_ae) hF₀_ae
    rw [eLpNorm_congr_ae hae_sub, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      hsm.aestronglyMeasurable]
  have h_pt_s : ∀ s : ℝ, ENNReal.ofReal (K ρ s) * eLpNorm (fun t => F (t - s) - F t) p volume ≤
      ENNReal.ofReal (K ρ s) * ENNReal.ofReal ε₀ := fun s => by
    by_cases hs : K ρ s = 0
    · simp [hs]
    · have hs_mem := hK_supp ρ hρ (subset_tsupport _ hs)
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      rw [h_eLp_shift s]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm, hG_zero] using (hδ hs_dist).le)) bot_le
  have hk_lint : ∫⁻ s, ENNReal.ofReal (K ρ s) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall (hK_nonneg ρ hρ)),
      hK_int ρ hρ, ENNReal.ofReal_one]
  calc
    eLpNorm (fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) t - F t) p volume
        ≤ ∫⁻ s, ENNReal.ofReal (K ρ s) * eLpNorm (fun t => F (t - s) - F t) p volume := by
          refine hmink.trans_eq (lintegral_congr fun s => ?_)
          simpa using h_eval_s s
    _ ≤ ∫⁻ s, ENNReal.ofReal (K ρ s) * ENNReal.ofReal ε₀ := lintegral_mono h_pt_s
    _ = (∫⁻ s, ENNReal.ofReal (K ρ s)) * ENNReal.ofReal ε₀ :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hk_cont.measurable)
    _ = ENNReal.ofReal ε₀ := by rw [hk_lint, one_mul]
    _ ≤ ε := hε₀_le

end Helpers

private lemma tendsto_eLpNorm_timeMollify_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) (moll : ℝ → (ℝ → E) → ℝ → E)
    (K : ℝ → ℝ → ℝ) (hK_cont : ∀ ρ, 0 < ρ → Continuous (K ρ))
    (hK_supp : ∀ ρ, 0 < ρ → tsupport (K ρ) ⊆ Ioo (-ρ) ρ)
    (hK_nonneg : ∀ ρ, 0 < ρ → ∀ s, 0 ≤ K ρ s) (hK_int : ∀ ρ, 0 < ρ → ∫ s, K ρ s = 1)
    (hmoll : ∀ ρ, moll ρ f = K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) :
    Tendsto (fun ρ => eLpNorm (fun t => moll ρ f t - f t) p (volume.restrict (Ioo 0 T)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_eLpNorm_conv_kernel_sub hp hp_top K hK_cont hK_supp hK_nonneg hK_int
    (memLp_zeroExtendTime_iff.mpr hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ _
  have hae : (fun t => moll ρ f t - f t) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExtendTime T f) t -
        zeroExtendTime T f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hmoll ρ]
    simp [zeroExtendTime, ht]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- `L^p` convergence on `(0, T)` (`1 ≤ p < ∞`) for `forwardTimeMollify` as `ρ → 0⁺`. -/
theorem tendsto_eLpNorm_forwardTimeMollify_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ψ : OneSidedTimeKernel) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ρ => eLpNorm (fun t => forwardTimeMollify ψ ρ T f t - f t)
      p (volume.restrict (Ioo 0 T))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_timeMollify_sub hp hp_top T hf (fun ρ => forwardTimeMollify ψ ρ T) ψ.scaled
    (fun ρ _ => (ψ.scaled_contDiff ρ).continuous)
    (fun ρ hρ => (ψ.tsupport_scaled_subset hρ).trans (Ioo_subset_Ioo_left (by linarith)))
    (fun ρ hρ => ψ.scaled_nonneg hρ) (fun ρ hρ => ψ.integral_scaled hρ) (fun _ => rfl)

/-- `L^p` convergence on `(0, T)` (`1 ≤ p < ∞`) for `backwardTimeMollify` as `ρ → 0⁺`. -/
theorem tendsto_eLpNorm_backwardTimeMollify_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ψ : OneSidedTimeKernel) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (T : ℝ) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ρ => eLpNorm (fun t => backwardTimeMollify ψ ρ T f t - f t)
      p (volume.restrict (Ioo 0 T))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_timeMollify_sub hp hp_top T hf (fun ρ => backwardTimeMollify ψ ρ T) ψ.reflected
    (fun ρ _ => (ψ.reflected_contDiff ρ).continuous)
    (fun ρ hρ => (ψ.tsupport_reflected_subset hρ).trans (Ioo_subset_Ioo_right (by linarith)))
    (fun ρ hρ => ψ.reflected_nonneg hρ) (fun ρ hρ => ψ.integral_reflected hρ) (fun _ => rfl)

end

end AnalysisBase.TimeSpaces.OneSidedMollifier
