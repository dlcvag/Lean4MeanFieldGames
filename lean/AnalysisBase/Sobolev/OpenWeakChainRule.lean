/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakCalculus

/-!
# The chain rule for weak derivatives on an open set

For `u` with weak derivative `g` on `U` and `F : ℝ → ℝ` of class `C¹` with bounded derivative,
`F ∘ u` has weak derivative `F'(u) g` (`HasWeakDerivOn.comp_contDiff`).

The proof mollifies `u` locally (`exists_smooth_approx`): for the smooth approximations the chain
rule is classical, `F ∘ uₙ → F ∘ u` and `D(F ∘ uₙ) = F'(uₙ) D uₙ → F'(u) g` in `L¹` on a
neighbourhood of the support of the test function, the latter along a subsequence converging
almost everywhere (dominated convergence).
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E}
  {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}

/-- A `C¹` function of one variable with `|F'| ≤ M` is `M`-Lipschitz. -/
theorem abs_sub_le_of_abs_deriv_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ t, |deriv F t| ≤ M) (a b : ℝ) : |F a - F b| ≤ M * |a - b| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlip : LipschitzWith M.toNNReal F :=
    lipschitzWith_of_nnnorm_deriv_le (hF.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal M hM0]
      simpa using hM x
  have := hlip.dist_le_mul a b
  simpa [Real.dist_eq, Real.coe_toNNReal M hM0] using this

/-- Composition of a locally integrable function with a Lipschitz `C¹` function is locally
integrable. -/
theorem LocallyIntegrableOn.comp_contDiff (hU : IsOpen U) (hu : LocallyIntegrableOn u U μ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ t, |deriv F t| ≤ M) :
    LocallyIntegrableOn (fun x => F (u x)) U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro k hk hkc
  have h1 := hu.integrableOn_compact_subset hk hkc
  have hm : AEStronglyMeasurable (fun x => F (u x)) (μ.restrict k) :=
    hF.continuous.comp_aestronglyMeasurable h1.aestronglyMeasurable
  have : IsFiniteMeasure (μ.restrict k) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hkc.measure_lt_top⟩
  refine Integrable.mono' (g := fun x => |F 0| + M * ‖u x‖)
    ((integrable_const _).add (h1.norm.const_mul M)) hm (ae_of_all _ fun x => ?_)
  have := abs_sub_le_of_abs_deriv_le hF hM (u x) 0
  simp only [sub_zero] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |F (u x)| ≤ |F 0| + |F (u x) - F 0| := by
    calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
      _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
  linarith

/-- **Dominated convergence in `L¹` against a fixed integrable function.** -/
theorem tendsto_eLpNorm_one_mul_of_ae_tendsto {ν : Measure E} {G : E → ℝ}
    (hG : Integrable G ν) {c : ℕ → E → ℝ} {B : ℝ} (hm : ∀ k, AEStronglyMeasurable (c k) ν)
    (hb : ∀ k, ∀ᵐ x ∂ν, |c k x| ≤ B) (hl : ∀ᵐ x ∂ν, Tendsto (fun k => c k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => c k x * G x) 1 ν) atTop (𝓝 0) := by
  have e : ∀ k, eLpNorm (fun x => c k x * G x) 1 ν = ∫⁻ x, ‖c k x * G x‖ₑ ∂ν := fun k =>
    eLpNorm_one_eq_lintegral_enorm ((hm k).mul hG.aestronglyMeasurable)
  refine Tendsto.congr (fun k => (e k).symm) ?_
  have := tendsto_lintegral_of_dominated_convergence' (μ := ν)
    (F := fun k x => ‖c k x * G x‖ₑ) (f := fun _ => (0 : ℝ≥0∞))
    (bound := fun x => ENNReal.ofReal B * ‖G x‖ₑ)
    (fun k => ((hm k).mul hG.aestronglyMeasurable).enorm)
    (fun k => by
      filter_upwards [hb k] with x hx
      rw [enorm_mul]
      refine mul_le_mul_left ?_ _
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hx)
    (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.hasFiniteIntegral.ne)
    (by
      filter_upwards [hl] with x hx
      have h0 : Tendsto (fun k => c k x * G x) atTop (𝓝 (0 * G x)) := hx.mul_const _
      rw [zero_mul] at h0
      have := (continuous_enorm.tendsto (0 : ℝ)).comp h0
      simpa [Function.comp_def] using this)
  simpa using this

/-- **The chain rule.** If `u` has weak derivative `g` on `U` and `F : ℝ → ℝ` is of class `C¹`
with bounded derivative, then `F ∘ u` has weak derivative `F'(u) g`. -/
theorem HasWeakDerivOn.comp_contDiff (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ t, |deriv F t| ≤ M) :
    HasWeakDerivOn μ U (fun x => F (u x)) (fun x => deriv F (u x) • g x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hFc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hlip := abs_sub_le_of_abs_deriv_le hF hM
  have hdF_le : ∀ t, ‖deriv F t‖ ≤ M := fun t => by simpa using hM t
  have hloc1 : LocallyIntegrableOn (fun x => F (u x)) U μ :=
    LocallyIntegrableOn.comp_contDiff hU h.1 hF hM
  have hgv : ∀ v, LocallyIntegrableOn (fun x => g x v) U μ := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1
  have hmeasDF : AEStronglyMeasurable (fun x => deriv F (u x)) (μ.restrict U) :=
    hFc.comp_aestronglyMeasurable h.1.aestronglyMeasurable
  have hloc2 : LocallyIntegrableOn (fun x => deriv F (u x) • g x) U μ := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro k hk hkc
    exact (h.2.1.integrableOn_compact_subset hk hkc).bdd_smul M
      (hmeasDF.mono_measure (Measure.restrict_mono hk le_rfl)) (ae_of_all _ fun x => hdF_le (u x))
  have hloc2v : ∀ v, LocallyIntegrableOn (fun x => deriv F (u x) * g x v) U μ := fun v => by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro k hk hkc
    exact ((hgv v).integrableOn_compact_subset hk hkc).bdd_smul M
      (hmeasDF.mono_measure (Measure.restrict_mono hk le_rfl)) (ae_of_all _ fun x => hdF_le (u x))
  refine ⟨hloc1, hloc2, fun φ hφ v => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  obtain ⟨δ, -, hδ, -, -, -, -, hVc, hVU⟩ := exists_cutoff hU hφ.2.1 hφ.2.2
  obtain ⟨χ, N, -, -, -, -, hsmooth, -, h4, h5⟩ :=
    exists_smooth_approx hU h (V := thickening δ (tsupport φ)) isOpen_thickening hVc hVU
  set V := thickening δ (tsupport φ) with hV
  have hVo : IsOpen V := isOpen_thickening
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hφV : tsupport φ ⊆ V := self_subset_thickening hδ _
  set w : ℕ → E → ℝ := fun n => mol μ n ⋆[lsmul ℝ ℝ, μ] fun x => χ x * u x with hw
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hsmooth n).of_le (by simp)
  -- an almost everywhere convergent subsequence
  have hmeasure : TendstoInMeasure (μ.restrict V) w atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h4
  obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hnsT : Tendsto ns atTop atTop := hns.tendsto_atTop
  have h4' := h4.comp hnsT
  have h5' := (h5 v).comp hnsT
  have huV : AEStronglyMeasurable u (μ.restrict V) := (h.1.mono_set hVU').aestronglyMeasurable
  have hgvV : AEStronglyMeasurable (fun x => g x v) (μ.restrict V) :=
    ((hgv v).mono_set hVU').aestronglyMeasurable
  have hgvI : Integrable (fun x => g x v) (μ.restrict V) :=
    (((hgv v).integrableOn_compact_subset hVU hVc).mono_set subset_closure : IntegrableOn _ V μ)
  have hwd_cont : ∀ n, Continuous fun x => fderiv ℝ (w n) x v := fun n =>
    ((hsmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the identity for the smooth approximations
  have hzero : ∀ x, x ∉ tsupport φ → φ x = 0 ∧ fderiv ℝ φ x v = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, IsTestOn.fderiv_apply_eq_zero hx v⟩
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x v := hφ.2.1.fderiv_apply (𝕜 := ℝ) v
  have hdt : tsupport (fun x => fderiv ℝ φ x v) ⊆ V :=
    (tsupport_fderiv_apply_subset_of v).trans hφV
  have hd : ∀ n x, fderiv ℝ (F ∘ w n) x v = deriv F (w n x) * fderiv ℝ (w n) x v := by
    intro n x
    have := ((hF.differentiable one_ne_zero (w n x)).hasDerivAt).comp_hasFDerivAt x
      (((hw1 n).differentiable one_ne_zero x).hasFDerivAt)
    rw [this.fderiv]
    simp
  have hint : ∀ n, ∫ x in V, F (w n x) * fderiv ℝ φ x v ∂μ =
      -∫ x in V, (deriv F (w n x) * fderiv ℝ (w n) x v) * φ x ∂μ := by
    intro n
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
    · have := integral_mul_fderiv_of_contDiff (μ := μ) (hF.comp (hw1 n)) hφ1 hφ.2.1 v
      simpa only [hd n, Function.comp_apply] using this
    · intro x hx
      simp [(hzero x fun h' => hx (hφV h')).1]
    · intro x hx
      simp [(hzero x fun h' => hx (hφV h')).2]
  -- convergence of the zeroth order term
  have conv1 : Tendsto (fun k => eLpNorm (fun x => F (w (ns k) x) - F (u x)) 1 (μ.restrict V))
      atTop (𝓝 0) := by
    have hup := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h4'
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun i => bot_le) fun k => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => w (ns k) x - u x) ?_
      (ae_of_all _ fun x => ?_) 1
    · exact ((hF.continuous.comp (hw1 (ns k)).continuous).aestronglyMeasurable).sub
        (hF.continuous.comp_aestronglyMeasurable huV)
    · simpa [Real.norm_eq_abs] using hlip (w (ns k) x) (u x)
  have L1 : Tendsto (fun k => ∫ x in V, F (w (ns k) x) * fderiv ℝ φ x v ∂μ) atTop
      (𝓝 (∫ x in V, F (u x) * fderiv ℝ φ x v ∂μ)) :=
    tendsto_setIntegral_mul_of_tendsto_eLpNorm hVo le_rfl
      (f := fun k x => F (w (ns k) x)) (F := fun x => F (u x))
      (fun k => (hF.continuous.comp (hw1 (ns k)).continuous).continuousOn.locallyIntegrableOn
        hVo.measurableSet)
      (hloc1.mono_set hVU') conv1 hdφ hdc hdt
  -- convergence of the first order term
  have convB : Tendsto (fun k => eLpNorm
      (fun x => (deriv F (w (ns k) x) - deriv F (u x)) * g x v) 1 (μ.restrict V)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_one_mul_of_ae_tendsto hgvI (B := 2 * M) (fun k => ?_) (fun k => ?_) ?_
    · exact ((hFc.comp (hw1 (ns k)).continuous).aestronglyMeasurable).sub
        (hFc.comp_aestronglyMeasurable huV)
    · refine ae_of_all _ fun x => ?_
      have h1 := hM (w (ns k) x)
      have h2 := hM (u x)
      calc |deriv F (w (ns k) x) - deriv F (u x)|
          ≤ |deriv F (w (ns k) x)| + |deriv F (u x)| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    · filter_upwards [hae] with x hx
      have := (hFc.tendsto (u x)).comp hx
      simpa [sub_eq_zero] using (this.sub_const (deriv F (u x)))
  have conv2 : Tendsto (fun k => eLpNorm (fun x => deriv F (w (ns k) x) * fderiv ℝ (w (ns k)) x v -
      deriv F (u x) * g x v) 1 (μ.restrict V)) atTop (𝓝 0) := by
    have hA : Tendsto (fun k => ENNReal.ofReal M * eLpNorm (fun x => fderiv ℝ (w (ns k)) x v -
        g x v) 1 (μ.restrict V)) atTop (𝓝 (ENNReal.ofReal M * 0)) :=
      ENNReal.Tendsto.const_mul h5' (Or.inr ENNReal.ofReal_ne_top)
    have hAB := hA.add convB
    rw [mul_zero, add_zero] at hAB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB
      (fun i => bot_le) fun k => ?_
    have hmA : AEStronglyMeasurable (fun x => deriv F (w (ns k) x) *
        (fderiv ℝ (w (ns k)) x v - g x v)) (μ.restrict V) :=
      ((hFc.comp (hw1 (ns k)).continuous).aestronglyMeasurable).mul
        ((hwd_cont (ns k)).aestronglyMeasurable.sub hgvV)
    have hmB : AEStronglyMeasurable (fun x => (deriv F (w (ns k) x) - deriv F (u x)) * g x v)
        (μ.restrict V) :=
      (((hFc.comp (hw1 (ns k)).continuous).aestronglyMeasurable).sub
        (hFc.comp_aestronglyMeasurable huV)).mul hgvV
    have heq : (fun x => deriv F (w (ns k) x) * fderiv ℝ (w (ns k)) x v - deriv F (u x) * g x v) =
        (fun x => deriv F (w (ns k) x) * (fderiv ℝ (w (ns k)) x v - g x v)) +
        (fun x => (deriv F (w (ns k) x) - deriv F (u x)) * g x v) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [heq]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => fderiv ℝ (w (ns k)) x v - g x v)
      hmA (ae_of_all _ fun x => ?_) 1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hdF_le _) (norm_nonneg _)
  have L2 : Tendsto (fun k => ∫ x in V, (deriv F (w (ns k) x) * fderiv ℝ (w (ns k)) x v) * φ x ∂μ)
      atTop (𝓝 (∫ x in V, (deriv F (u x) * g x v) * φ x ∂μ)) := by
    refine tendsto_setIntegral_mul_of_tendsto_eLpNorm hVo le_rfl
      (f := fun k x => deriv F (w (ns k) x) * fderiv ℝ (w (ns k)) x v)
      (F := fun x => deriv F (u x) * g x v) (fun k => ?_) ((hloc2v v).mono_set hVU') conv2
      hφ.continuous hφ.2.1 hφV
    exact ((hFc.comp (hw1 (ns k)).continuous).mul
      (hwd_cont (ns k))).continuousOn.locallyIntegrableOn hVo.measurableSet
  have hlim : ∫ x in V, F (u x) * fderiv ℝ φ x v ∂μ =
      -∫ x in V, (deriv F (u x) * g x v) * φ x ∂μ :=
    tendsto_nhds_unique (L1.congr fun k => hint (ns k)) L2.neg
  have hVU'' : V ⊆ U := hVU'
  have e1 : ∫ x in U, F (u x) * fderiv ℝ φ x v ∂μ = ∫ x in V, F (u x) * fderiv ℝ φ x v ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU'' fun x hx => by
      simp [(hzero x fun h' => hx.2 (hφV h')).2]
  have e2 : ∫ x in U, (deriv F (u x) * g x v) * φ x ∂μ =
      ∫ x in V, (deriv F (u x) * g x v) * φ x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU'' fun x hx => by
      simp [(hzero x fun h' => hx.2 (hφV h')).1]
  simp only [smul_apply, smul_eq_mul]
  rw [e1, e2, hlim]

end

end AnalysisBase.Sobolev.OpenWeak
