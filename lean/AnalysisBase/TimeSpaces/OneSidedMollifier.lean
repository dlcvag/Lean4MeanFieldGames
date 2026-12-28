/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Lp.Young
import AnalysisBase.Sobolev.CylinderSmoothing
import AnalysisBase.TimeSpaces.OneSidedMollifierKernel
import AnalysisBase.TimeSpaces.OneSidedMollifierEstimates

/-! # One-sided time mollifiers on the space-time cylinder `(0, T) × 𝕋^d`

The forward and backward one-sided time mollifications of real functions on the cylinder
`(0, T) × 𝕋^d` (extended by zero outside `(0, T)` in time), built from the one-dimensional kernels
of
`OneSidedMollifierKernel` and its `L^p` estimates (`OneSidedMollifierEstimates`):

* almost-everywhere smoothness in time, identification with the time smoothing operator;
* adjointness against Hölder-conjugate test functions;
* support preservation for test functions vanishing near `T` (compact support in `[0, T)`) or near
  `0` (compact support in `(0, T]`);
* `L^p` contraction, `L^p` convergence as `ρ → 0⁺` (`1 ≤ p < ∞`) and the derivative estimate
  `‖∂ₜ(ψ_ρ ⋆ₜ f̃)‖_{L^p} ≤ (∫ |ψ'| / ρ) ‖f‖_{L^p}`.

Sources: Gilbarg and Trudinger (`GilTru`), Section 7.2;
Evans (`evansPartialDifferentialEquations2010`), Appendix C.4;
Brezis (`brezisFunctionalAnalysisSobolev2010`), Section 4.4. -/

open MeasureTheory Set Filter Topology Function ContinuousLinearMap Metric
open scoped ENNReal ContDiff Convolution Topology
open AnalysisBase.Domains AnalysisBase.Sobolev AnalysisBase.Sobolev.Cylinder AnalysisBase.Lp

namespace AnalysisBase.TimeSpaces.OneSidedMollifier

noncomputable section
open AnalysisBase.TimeSpaces.OneSidedMollifier.Helpers

/-! ### One-sided time mollifiers on the space-time cylinder `(0, T) × 𝕋^d` -/

/-- Extension of a cylinder function by zero in time outside `(0, T)`. -/
def cylinderZeroExtend {d : ℕ} (T : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => zeroExtendTime T (fun t => f (t, z.2)) z.1

/-- Forward one-sided time mollification `ψ_ρ ⋆ₜ f̃` on the cylinder `(0, T) × 𝕋^d`. -/
def cylinderForwardTimeMollify {d : ℕ} (ψ : OneSidedTimeKernel) (ρ T : ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  forwardTimeMollify ψ ρ T (fun t => f (t, z.2)) z.1

/-- Backward one-sided time mollification `ψ̌_ρ ⋆ₜ f̃` on the cylinder `(0, T) × 𝕋^d`. -/
def cylinderBackwardTimeMollify {d : ℕ} (ψ : OneSidedTimeKernel) (ρ T : ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  backwardTimeMollify ψ ρ T (fun t => f (t, z.2)) z.1

/-- `cylinderForwardTimeMollify` agrees with `AnalysisBase.Sobolev.timeSmooth` for the shifted
forward kernel `w t s = ψ_ρ(t - s)`. -/
theorem cylinderForwardTimeMollify_eq_timeSmooth {d : ℕ} (ψ : OneSidedTimeKernel) (ρ T : ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    cylinderForwardTimeMollify ψ ρ T f z =
      timeSmooth T (fun t s => ψ.scaled ρ (t - s)) f z := by
  unfold cylinderForwardTimeMollify forwardTimeMollify timeSmooth
  simpa [smul_eq_mul] using conv_zeroExtendTime_eq (ψ.scaled ρ) T (fun t => f (t, z.2)) z.1

/-- `cylinderBackwardTimeMollify` agrees with `AnalysisBase.Sobolev.timeSmooth` for the shifted
reflected kernel `w t s = ψ_ρ(s - t)`. -/
theorem cylinderBackwardTimeMollify_eq_timeSmooth {d : ℕ} (ψ : OneSidedTimeKernel) (ρ T : ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    cylinderBackwardTimeMollify ψ ρ T f z =
      timeSmooth T (fun t s => ψ.scaled ρ (s - t)) f z := by
  unfold cylinderBackwardTimeMollify backwardTimeMollify timeSmooth
  have h := conv_zeroExtendTime_eq (ψ.reflected ρ) T (fun t => f (t, z.2)) z.1
  simpa [OneSidedTimeKernel.reflected, smul_eq_mul] using h

/-- For an integrable cylinder function `f`, `cylinderForwardTimeMollify ψ ρ T f (·, x)` is
smooth of class `C^∞` in time on almost every spatial fiber `x ∈ 𝕋^d`. -/
theorem ae_contDiff_cylinderForwardTimeMollify {d : ℕ} (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    ∀ᵐ x ∂torusMeasure d, ContDiff ℝ ∞ (fun t => cylinderForwardTimeMollify ψ ρ T f (t, x)) := by
  filter_upwards [hf.prod_left_ae] with x hfx
  exact contDiff_forwardTimeMollify ψ hρ T hfx

/-- For an integrable cylinder function `f`, `cylinderBackwardTimeMollify ψ ρ T f (·, x)` is
smooth of class `C^∞` in time on almost every spatial fiber `x ∈ 𝕋^d`. -/
theorem ae_contDiff_cylinderBackwardTimeMollify {d : ℕ} (ψ : OneSidedTimeKernel) {ρ : ℝ}
    (hρ : 0 < ρ) {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    ∀ᵐ x ∂torusMeasure d, ContDiff ℝ ∞ (fun t => cylinderBackwardTimeMollify ψ ρ T f (t, x)) := by
  filter_upwards [hf.prod_left_ae] with x hfx
  exact contDiff_backwardTimeMollify ψ hρ T hfx

private lemma cylinderMeasure_eq_prod_restrict (d : ℕ) (T : ℝ) :
    cylinderMeasure d T =
      ((volume : Measure ℝ).prod (torusMeasure d)).restrict (Ioo 0 T ×ˢ univ) := by
  rw [cylinderMeasure, ← Measure.restrict_univ (μ := torusMeasure d), Measure.prod_restrict]
  simp

private lemma memLp_cylinderZeroExtend {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (cylinderZeroExtend T f) p ((volume : Measure ℝ).prod (torusMeasure d)) ∧
      eLpNorm (cylinderZeroExtend T f) p ((volume : Measure ℝ).prod (torusMeasure d)) =
        eLpNorm f p (cylinderMeasure d T) := by
  have h_eq : cylinderZeroExtend T f = (Ioo 0 T ×ˢ univ).indicator f := by
    ext z
    by_cases hz : z.1 ∈ Ioo 0 T <;> simp [cylinderZeroExtend, zeroExtendTime, hz]
  have hm : NullMeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))
      ((volume : Measure ℝ).prod (torusMeasure d)) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet
  rw [h_eq, memLp_indicator_iff_restrict hm, eLpNorm_indicator_eq_eLpNorm_restrict hm,
    ← cylinderMeasure_eq_prod_restrict d T]
  exact ⟨hf, rfl⟩

private lemma conv_eq_timeConv_cylinderZeroExtend {d : ℕ} (k : ℝ → ℝ) (T : ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      zeroExtendTime T (fun t => f (t, z.2))) z.1) =
      ∫ s, k s * cylinderZeroExtend T f (z.1 - s, z.2) := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, cylinderZeroExtend,
    zeroExtendTime]

private lemma ae_shift_eq {d : ℕ} {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (hP : ∀ᵐ w ∂(volume : Measure ℝ).prod (torusMeasure d), P w) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (torusMeasure d), ∀ᵐ s ∂volume, P (z.1 - s, z.2) := by
  have hswap : ∀ᵐ p ∂(torusMeasure d).prod (volume : Measure ℝ), P (p.2, p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_of_ae_prod hswap)]
    with z hz
  exact (Measure.measurePreserving_sub_left volume z.1).quasiMeasurePreserving.ae hz

private lemma memLp_and_eLpNorm_timeConv_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : MemLp F p ((volume : Measure ℝ).prod (torusMeasure d))) :
    MemLp (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2)) p
        ((volume : Measure ℝ).prod (torusMeasure d)) ∧
      eLpNorm (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2)) p
          ((volume : Measure ℝ).prod (torusMeasure d)) ≤
        ENNReal.ofReal (∫ s, |k s|) *
          eLpNorm F p ((volume : Measure ℝ).prod (torusMeasure d)) := by
  let μprod : Measure (ℝ × UnitAddTorus (Fin d)) := (volume : Measure ℝ).prod (torusMeasure d)
  let F₀ : ℝ × UnitAddTorus (Fin d) → ℝ := hF.aestronglyMeasurable.mk F
  have hF₀_meas : Measurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF₀_ae : F =ᵐ[μprod] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hTF_eq : (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2)) =ᵐ[μprod]
      fun z => ∫ s, k s * F₀ (z.1 - s, z.2) := by
    filter_upwards [ae_shift_eq hF₀_ae] with z hz
    refine integral_congr_ae ?_
    filter_upwards [hz] with s hs
    rw [hs]
  have hk_int : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have hk_meas : Measurable k := hk.measurable
  have hG_meas : Measurable (fun q : (ℝ × UnitAddTorus (Fin d)) × ℝ =>
      k q.2 * F₀ (q.1.1 - q.2, q.1.2)) :=
    (hk_meas.comp continuous_snd.measurable).mul
      (hF₀_meas.comp ((measurable_fst.comp measurable_fst |>.sub measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))
  have hTF_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2)) μprod :=
    (hG_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.congr hTF_eq.symm
  have hk_norm_enorm : (∫⁻ s, ‖k s‖ₑ) = ENNReal.ofReal (∫ s, |k s|) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hk_int]
    simp [Real.norm_eq_abs]
  by_cases hp_top : p = ⊤
  · subst hp_top
    let M : ℝ≥0∞ := eLpNorm F ⊤ μprod
    have hF_le : ∀ᵐ w ∂μprod, ‖F w‖ₑ ≤ M := by
      have h1 : ∀ᵐ w ∂μprod, ‖F w‖ₑ ≤ eLpNormEssSup F μprod := ae_le_eLpNormEssSup
      rwa [← eLpNorm_exponent_top hF.aestronglyMeasurable] at h1
    have hF₀_le : ∀ᵐ w ∂μprod, ‖F₀ w‖ₑ ≤ M := by
      filter_upwards [hF_le, hF₀_ae] with w hw hweq
      rwa [← hweq]
    have h_bd : eLpNorm (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2))
        ⊤ μprod ≤ ENNReal.ofReal (∫ s, |k s|) * M := by
      rw [eLpNorm_exponent_top hTF_meas]
      refine eLpNormEssSup_le_of_ae_enorm_bound ?_
      filter_upwards [hTF_eq, ae_shift_eq hF₀_le] with z hz_eq hz_le
      rw [hz_eq]
      calc
        ‖∫ s, k s * F₀ (z.1 - s, z.2)‖ₑ
            ≤ ∫⁻ s, ‖k s * F₀ (z.1 - s, z.2)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ s, ‖k s‖ₑ * M :=
          lintegral_mono_ae (hz_le.mono fun s hs => by
            rw [enorm_mul]; exact mul_le_mul_of_nonneg_left hs bot_le)
        _ = ENNReal.ofReal (∫ s, |k s|) * M := by
          rw [lintegral_mul_const _ hk_meas.enorm, hk_norm_enorm]
    exact ⟨h_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top), h_bd⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_real : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
    let ψM : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ≥0∞ :=
      fun z s => ‖k s‖ₑ * ‖F₀ (z.1 - s, z.2)‖ₑ
    have hψM_meas : Measurable (Function.uncurry ψM) :=
      (hk_meas.comp continuous_snd.measurable).enorm.mul
        (hF₀_meas.comp ((measurable_fst.comp measurable_fst |>.sub measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))).enorm
    have h_bd : eLpNorm (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, k s * F (z.1 - s, z.2))
        p μprod ≤ ENNReal.ofReal (∫ s, |k s|) * eLpNorm F p μprod := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hTF_meas]
      have h1 : (∫⁻ z, ‖∫ s, k s * F (z.1 - s, z.2)‖ₑ ^ p.toReal ∂μprod) ^ (1 / p.toReal) ≤
          (∫⁻ z, (∫⁻ s, ψM z s) ^ p.toReal ∂μprod) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hp_pos.le)
        filter_upwards [hTF_eq] with z hz
        rw [hz]
        exact ENNReal.rpow_le_rpow
          ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun s => enorm_mul _ _))
          hp_pos.le
      refine h1.trans ((lintegral_Lp_lintegral_le hp_real hψM_meas).trans_eq ?_)
      have h_inner : ∀ s : ℝ, (∫⁻ z, ψM z s ^ p.toReal ∂μprod) ^ (1 / p.toReal) =
          ‖k s‖ₑ * eLpNorm F p μprod := fun s => by
        have h_congr : (fun z => ψM z s ^ p.toReal) =
            fun z => ‖k s‖ₑ ^ p.toReal * ‖F₀ (z.1 - s, z.2)‖ₑ ^ p.toReal :=
          funext fun z => ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
        have h_sub_mp : MeasurePreserving (fun t : ℝ => t - s) volume volume := by
          simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)
        have h_mp : MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2))
            μprod μprod :=
          h_sub_mp.prod (MeasurePreserving.id _)
        have hF₀s_meas : Measurable (fun z : ℝ × UnitAddTorus (Fin d) => F₀ (z.1 - s, z.2)) :=
          hF₀_meas.comp h_mp.measurable
        have h_lint : (∫⁻ z, ‖F₀ (z.1 - s, z.2)‖ₑ ^ p.toReal ∂μprod) =
            ∫⁻ w, ‖F₀ w‖ₑ ^ p.toReal ∂μprod := by
          change ∫⁻ z, (fun w => ‖F₀ w‖ₑ ^ p.toReal) (z.1 - s, z.2) ∂μprod = _
          exact h_mp.lintegral_comp (hF₀_meas.enorm.pow_const p.toReal)
        rw [h_congr, lintegral_const_mul _ (hF₀s_meas.enorm.pow_const p.toReal), h_lint,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        congr 1
        rw [eLpNorm_congr_ae hF₀_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
          hF₀_meas.aestronglyMeasurable]
      simp_rw [h_inner]
      rw [lintegral_mul_const _ hk_meas.enorm, hk_norm_enorm]
    exact ⟨h_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top), h_bd⟩

private lemma eLpNorm_cylinderTimeMollify_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T))
    (moll : (ℝ × UnitAddTorus (Fin d) → ℝ) → ℝ × UnitAddTorus (Fin d) → ℝ)
    (k : ℝ → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk_nn : ∀ s, 0 ≤ k s) (hk_int : ∫ s, k s = 1)
    (hmoll : ∀ z, moll f z = ∫ s, k s * cylinderZeroExtend T f (z.1 - s, z.2)) :
    MemLp (moll f) p (cylinderMeasure d T) ∧
      eLpNorm (moll f) p (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) := by
  obtain ⟨hf_ext, hf_eq⟩ := memLp_cylinderZeroExtend hf
  have h := memLp_and_eLpNorm_timeConv_le hp hk hkc hf_ext
  have hnorm : ∫ s, |k s| = 1 := by
    rw [integral_congr_ae (Eventually.of_forall fun s => abs_of_nonneg (hk_nn s)), hk_int]
  rw [hnorm, ENNReal.ofReal_one, one_mul, hf_eq] at h
  rw [show moll f = fun z => ∫ s, k s * cylinderZeroExtend T f (z.1 - s, z.2) from funext hmoll]
  have hmono : cylinderMeasure d T ≤ (volume : Measure ℝ).prod (torusMeasure d) := by
    rw [cylinderMeasure_eq_prod_restrict]
    exact Measure.restrict_le_self
  exact ⟨h.1.mono_measure hmono, (eLpNorm_mono_measure _ hmono).trans h.2⟩

/-- Adjointness of `cylinderForwardTimeMollify` and `cylinderBackwardTimeMollify` on the cylinder
`(0, T) × 𝕋^d` for Hölder-conjugate exponents `[ENNReal.HolderTriple p q 1]`. -/
theorem cylinder_integral_forwardTimeMollify_mul_eq {d : ℕ} (ψ : OneSidedTimeKernel)
    {ρ : ℝ} (hρ : 0 < ρ) {T : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 1] {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g q (cylinderMeasure d T)) :
    ∫ z, cylinderForwardTimeMollify ψ ρ T f z * g z ∂cylinderMeasure d T =
      ∫ z, f z * cylinderBackwardTimeMollify ψ ρ T g z ∂cylinderMeasure d T := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  have h_fwd_mem : MemLp (cylinderForwardTimeMollify ψ ρ T f) p (cylinderMeasure d T) :=
    (eLpNorm_cylinderTimeMollify_le hp hf _ (ψ.scaled ρ) (ψ.scaled_contDiff ρ).continuous
      (ψ.hasCompactSupport_scaled hρ) (ψ.scaled_nonneg hρ) (ψ.integral_scaled hρ)
      (conv_eq_timeConv_cylinderZeroExtend (ψ.scaled ρ) T f)).1
  have h_bwd_mem : MemLp (cylinderBackwardTimeMollify ψ ρ T g) q (cylinderMeasure d T) :=
    (eLpNorm_cylinderTimeMollify_le hq hg _ (ψ.reflected ρ) (ψ.reflected_contDiff ρ).continuous
      (ψ.hasCompactSupport_reflected hρ) (ψ.reflected_nonneg hρ) (ψ.integral_reflected hρ)
      (conv_eq_timeConv_cylinderZeroExtend (ψ.reflected ρ) T g)).1
  have hL_int : Integrable (fun z => cylinderForwardTimeMollify ψ ρ T f z * g z)
      (cylinderMeasure d T) := h_fwd_mem.integrable_mul hg
  have hR_int : Integrable (fun z => f z * cylinderBackwardTimeMollify ψ ρ T g z)
      (cylinderMeasure d T) := hf.integrable_mul h_bwd_mem
  rw [cylinderMeasure, integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  refine integral_congr_ae ?_
  filter_upwards [(hf.integrable hp).prod_left_ae, (hg.integrable hq).prod_left_ae]
    with x hfx hgx
  exact integral_forwardTimeMollify_mul_eq ψ hρ T hfx hgx

private lemma cylinder_tsupport_subset_of_vanish {d : ℕ}
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} {u v : ℝ} (h : ∀ z, z.1 ∉ Icc u v → g z = 0) :
    HasCompactSupport g ∧ tsupport g ⊆ Icc u v ×ˢ univ := by
  have hcl : IsClosed (Icc u v ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isClosed_Icc.prod isClosed_univ
  have hts : tsupport g ⊆ Icc u v ×ˢ univ :=
    closure_minimal (fun z hz => by
      by_contra hnot
      exact hz (h z fun h1 => hnot ⟨h1, mem_univ _⟩)) hcl
  exact ⟨(isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) hts, hts⟩

private lemma cylinder_exists_vanish_near_T {d : ℕ} {T : ℝ} (hT : 0 < T)
    {φ : ℝ × UnitAddTorus (Fin d) → ℝ} (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ico 0 T ×ˢ univ) :
    ∃ c < T, ∀ x : UnitAddTorus (Fin d), ∀ t ∈ Ico c T, φ (t, x) = 0 := by
  by_cases hS_ne : (Prod.fst '' tsupport φ).Nonempty
  · obtain ⟨c₀, ⟨z₀, hz₀_mem, rfl⟩, hc₀_max⟩ :=
      (hφ_cs.image continuous_fst).exists_isMaxOn hS_ne continuous_id.continuousOn
    have hz₀_lt : z₀.1 < T := (hφ_sub hz₀_mem).1.2
    refine ⟨(z₀.1 + T) / 2, by linarith, fun x t ht => ?_⟩
    by_contra hne
    have hle : t ≤ z₀.1 := hc₀_max ⟨(t, x), subset_tsupport _ hne, rfl⟩
    linarith [ht.1]
  · refine ⟨0, hT, fun x t _ => ?_⟩
    by_contra hne
    exact hS_ne ⟨t, ⟨(t, x), subset_tsupport _ hne, rfl⟩⟩

private lemma cylinder_exists_vanish_near_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {φ : ℝ × UnitAddTorus (Fin d) → ℝ} (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioc 0 T ×ˢ univ) :
    ∃ c > 0, ∀ x : UnitAddTorus (Fin d), ∀ t ∈ Ioc 0 c, φ (t, x) = 0 := by
  by_cases hS_ne : (Prod.fst '' tsupport φ).Nonempty
  · obtain ⟨c₀, ⟨z₀, hz₀_mem, rfl⟩, hc₀_min⟩ :=
      (hφ_cs.image continuous_fst).exists_isMinOn hS_ne continuous_id.continuousOn
    have hz₀_pos : 0 < z₀.1 := (hφ_sub hz₀_mem).1.1
    refine ⟨z₀.1 / 2, half_pos hz₀_pos, fun x t ht => ?_⟩
    by_contra hne
    have hle : z₀.1 ≤ t := hc₀_min ⟨(t, x), subset_tsupport _ hne, rfl⟩
    linarith [ht.2]
  · refine ⟨T, hT, fun x t _ => ?_⟩
    by_contra hne
    exact hS_ne ⟨t, ⟨(t, x), subset_tsupport _ hne, rfl⟩⟩

/-- If a cylinder test `φ` has compact support in `[0, T) × 𝕋^d`, then for `ρ > 0` sufficiently
small, `cylinderForwardTimeMollify ψ ρ T φ` is compactly supported strictly inside
`(0, T) × 𝕋^d`. -/
theorem cylinderForwardTimeMollify_compactSupport_of_Ico {d : ℕ} (ψ : OneSidedTimeKernel)
    {T : ℝ} (hT : 0 < T) {φ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ico 0 T ×ˢ univ) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ →
      HasCompactSupport (cylinderForwardTimeMollify ψ ρ T φ) ∧
        tsupport (cylinderForwardTimeMollify ψ ρ T φ) ⊆ Ioo 0 T ×ˢ univ := by
  obtain ⟨c, hcT, hvan⟩ := cylinder_exists_vanish_near_T hT hφ_cs hφ_sub
  obtain ⟨a, b, ha, _, hb, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  refine ⟨T - c, sub_pos.mpr hcT, fun {ρ} ⟨hρ, _⟩ => ?_⟩
  have h_res := cylinder_tsupport_subset_of_vanish (d := d) (u := a * ρ) (v := c + b * ρ)
    (g := cylinderForwardTimeMollify ψ ρ T φ) fun z hz => by
      rcases not_and_or.mp hz with h1 | h2
      · exact forwardTimeMollify_eq_zero_of_le ψ hsupp hρ T (le_of_not_ge h1)
      · have hge : c + b * ρ ≤ z.1 := le_of_not_ge h2
        unfold cylinderForwardTimeMollify forwardTimeMollify
        rw [conv_zeroExtendTime_eq]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        by_cases hsc : s < c
        · have hzero : ψ ((z.1 - s) / ρ) = 0 := by
            by_contra hne
            exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2 ((lt_div_iff₀ hρ).mpr (by linarith))
          simp [OneSidedTimeKernel.scaled, hzero]
        · rw [hvan z.2 s ⟨not_lt.mp hsc, hs.2⟩, smul_zero]
  exact ⟨h_res.1, h_res.2.trans (Set.prod_mono (fun t ht => ⟨lt_of_lt_of_le (mul_pos ha hρ) ht.1,
    lt_of_le_of_lt ht.2 (by have : b * ρ < 1 * ρ := mul_lt_mul_of_pos_right hb hρ; linarith)⟩)
    Subset.rfl)⟩

/-- If a cylinder test `φ` has compact support in `[0, T) × 𝕋^d`, then there exists `c < T` such
that for every `ρ > 0`, `cylinderBackwardTimeMollify ψ ρ T φ` vanishes on `[c, ∞) × 𝕋^d`, has
compact support on `ℝ × 𝕋^d`, and has topological support inside `(-∞, T) × 𝕋^d`. -/
theorem cylinderBackwardTimeMollify_vanishes_near_T_of_Ico {d : ℕ} (ψ : OneSidedTimeKernel)
    {T : ℝ} (hT : 0 < T) {φ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ico 0 T ×ˢ univ) :
    ∃ c < T, ∀ {ρ : ℝ}, 0 < ρ →
      (∀ z : ℝ × UnitAddTorus (Fin d), c ≤ z.1 → cylinderBackwardTimeMollify ψ ρ T φ z = 0) ∧
        HasCompactSupport (cylinderBackwardTimeMollify ψ ρ T φ) ∧
        tsupport (cylinderBackwardTimeMollify ψ ρ T φ) ⊆ Iio T ×ˢ univ := by
  obtain ⟨c, hcT, hvan⟩ := cylinder_exists_vanish_near_T hT hφ_cs hφ_sub
  obtain ⟨_, b, _, _, _, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  refine ⟨c, hcT, fun {ρ} hρ => ?_⟩
  have hvan_all : ∀ z : ℝ × UnitAddTorus (Fin d), c ≤ z.1 →
      cylinderBackwardTimeMollify ψ ρ T φ z = 0 :=
    fun z hz => (backwardTimeMollify_vanishes_near_T ψ hcT hρ (hvan z.2)).1 z.1 hz
  have h_res := cylinder_tsupport_subset_of_vanish (d := d) (u := -(b * ρ)) (v := (c + T) / 2)
    (g := cylinderBackwardTimeMollify ψ ρ T φ) fun z hz => by
      rcases not_and_or.mp hz with h1 | h2
      · have hle : z.1 ≤ -(b * ρ) := le_of_not_ge h1
        unfold cylinderBackwardTimeMollify backwardTimeMollify
        rw [conv_zeroExtendTime_eq]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hzero : ψ ((s - z.1) / ρ) = 0 := by
          by_contra hne
          exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2
            ((lt_div_iff₀ hρ).mpr (by linarith [hs.1]))
        simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]
      · exact hvan_all z (by linarith [not_le.mp h2])
  exact ⟨hvan_all, h_res.1, h_res.2.trans (Set.prod_mono (fun t ht => lt_of_le_of_lt ht.2
    (by linarith)) Subset.rfl)⟩

/-- Symmetric support preservation: if `φ` has compact support in `(0, T] × 𝕋^d`, then for `ρ > 0`
sufficiently small, `cylinderBackwardTimeMollify ψ ρ T φ` is compactly supported strictly inside
`(0, T) × 𝕋^d`. -/
theorem cylinderBackwardTimeMollify_compactSupport_of_Ioc {d : ℕ} (ψ : OneSidedTimeKernel)
    {T : ℝ} (hT : 0 < T) {φ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ioc 0 T ×ˢ univ) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ →
      HasCompactSupport (cylinderBackwardTimeMollify ψ ρ T φ) ∧
        tsupport (cylinderBackwardTimeMollify ψ ρ T φ) ⊆ Ioo 0 T ×ˢ univ := by
  obtain ⟨c, hc_pos, hvan⟩ := cylinder_exists_vanish_near_zero hT hφ_cs hφ_sub
  obtain ⟨a, b, ha, _, hb, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  refine ⟨c, hc_pos, fun {ρ} ⟨hρ, _⟩ => ?_⟩
  have h_res := cylinder_tsupport_subset_of_vanish (d := d) (u := c - b * ρ) (v := T - a * ρ)
    (g := cylinderBackwardTimeMollify ψ ρ T φ) fun z hz => by
      rcases not_and_or.mp hz with h1 | h2
      · have hle : z.1 ≤ c - b * ρ := le_of_not_ge h1
        unfold cylinderBackwardTimeMollify backwardTimeMollify
        rw [conv_zeroExtendTime_eq]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        by_cases hsc : c < s
        · have hzero : ψ ((s - z.1) / ρ) = 0 := by
            by_contra hne
            exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2 ((lt_div_iff₀ hρ).mpr (by linarith))
          simp [OneSidedTimeKernel.reflected, OneSidedTimeKernel.scaled, hzero]
        · rw [hvan z.2 s ⟨hs.1, not_lt.mp hsc⟩, smul_zero]
      · exact backwardTimeMollify_eq_zero_of_ge ψ hsupp hρ T (le_of_not_ge h2)
  exact ⟨h_res.1, h_res.2.trans (Set.prod_mono (fun t ht =>
    ⟨lt_of_lt_of_le (by have : b * ρ < 1 * ρ := mul_lt_mul_of_pos_right hb hρ; linarith) ht.1,
      lt_of_le_of_lt ht.2 (by linarith [mul_pos ha hρ])⟩) Subset.rfl)⟩

/-- Symmetric vanishing near `t = 0`: if `φ` has compact support in `(0, T] × 𝕋^d`, then there
exists `c > 0` such that for every `ρ > 0`, `cylinderForwardTimeMollify ψ ρ T φ` vanishes on
`(-∞, c] × 𝕋^d`, has compact support on `ℝ × 𝕋^d`, and has topological support inside
`(0, ∞) × 𝕋^d`. -/
theorem cylinderForwardTimeMollify_vanishes_near_zero_of_Ioc {d : ℕ} (ψ : OneSidedTimeKernel)
    {T : ℝ} (hT : 0 < T) {φ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ioc 0 T ×ˢ univ) :
    ∃ c > 0, ∀ {ρ : ℝ}, 0 < ρ →
      (∀ z : ℝ × UnitAddTorus (Fin d), z.1 ≤ c → cylinderForwardTimeMollify ψ ρ T φ z = 0) ∧
        HasCompactSupport (cylinderForwardTimeMollify ψ ρ T φ) ∧
        tsupport (cylinderForwardTimeMollify ψ ρ T φ) ⊆ Ioi 0 ×ˢ univ := by
  obtain ⟨c, hc_pos, hvan⟩ := cylinder_exists_vanish_near_zero hT hφ_cs hφ_sub
  obtain ⟨_, b, _, _, _, hsupp⟩ := ψ.exists_tsupport_subset_Icc
  refine ⟨c, hc_pos, fun {ρ} hρ => ?_⟩
  have hvan_all : ∀ z : ℝ × UnitAddTorus (Fin d), z.1 ≤ c →
      cylinderForwardTimeMollify ψ ρ T φ z = 0 :=
    fun z hz => (forwardTimeMollify_vanishes_near_zero ψ hc_pos hρ (hvan z.2)).1 z.1 hz
  have h_res := cylinder_tsupport_subset_of_vanish (d := d) (u := c / 2) (v := T + b * ρ)
    (g := cylinderForwardTimeMollify ψ ρ T φ) fun z hz => by
      rcases not_and_or.mp hz with h1 | h2
      · exact hvan_all z (by linarith [not_le.mp h1])
      · have hge : T + b * ρ ≤ z.1 := le_of_not_ge h2
        unfold cylinderForwardTimeMollify forwardTimeMollify
        rw [conv_zeroExtendTime_eq]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hzero : ψ ((z.1 - s) / ρ) = 0 := by
          by_contra hne
          exact not_lt.mpr (hsupp (subset_tsupport _ hne)).2
            ((lt_div_iff₀ hρ).mpr (by linarith [hs.2]))
        simp [OneSidedTimeKernel.scaled, hzero]
  exact ⟨hvan_all, h_res.1, h_res.2.trans (Set.prod_mono (fun t ht =>
    lt_of_lt_of_le (half_pos hc_pos) ht.1) Subset.rfl)⟩

/-- `L^p` contraction (`1 ≤ p ≤ ∞`) on `(0, T) × 𝕋^d` for `cylinderForwardTimeMollify`. -/
theorem eLpNorm_cylinderForwardTimeMollify_le {d : ℕ} (ψ : OneSidedTimeKernel)
    {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (cylinderForwardTimeMollify ψ ρ T f) p (cylinderMeasure d T) ∧
      eLpNorm (cylinderForwardTimeMollify ψ ρ T f) p (cylinderMeasure d T) ≤
        eLpNorm f p (cylinderMeasure d T) :=
  eLpNorm_cylinderTimeMollify_le hp hf _ (ψ.scaled ρ) (ψ.scaled_contDiff ρ).continuous
    (ψ.hasCompactSupport_scaled hρ) (ψ.scaled_nonneg hρ) (ψ.integral_scaled hρ)
    (conv_eq_timeConv_cylinderZeroExtend (ψ.scaled ρ) T f)

/-- `L^p` contraction (`1 ≤ p ≤ ∞`) on `(0, T) × 𝕋^d` for `cylinderBackwardTimeMollify`. -/
theorem eLpNorm_cylinderBackwardTimeMollify_le {d : ℕ} (ψ : OneSidedTimeKernel)
    {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (cylinderBackwardTimeMollify ψ ρ T f) p (cylinderMeasure d T) ∧
      eLpNorm (cylinderBackwardTimeMollify ψ ρ T f) p (cylinderMeasure d T) ≤
        eLpNorm f p (cylinderMeasure d T) :=
  eLpNorm_cylinderTimeMollify_le hp hf _ (ψ.reflected ρ) (ψ.reflected_contDiff ρ).continuous
    (ψ.hasCompactSupport_reflected hρ) (ψ.reflected_nonneg hρ) (ψ.integral_reflected hρ)
    (conv_eq_timeConv_cylinderZeroExtend (ψ.reflected ρ) T f)

private lemma tendsto_eLpNorm_cylinderTimeConv_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) (K : ℝ → ℝ → ℝ) (hK_cont : ∀ ρ, 0 < ρ → Continuous (K ρ))
    (hK_supp : ∀ ρ, 0 < ρ → tsupport (K ρ) ⊆ Ioo (-ρ) ρ)
    (hK_nonneg : ∀ ρ, 0 < ρ → ∀ s, 0 ≤ K ρ s)
    (hK_int : ∀ ρ, 0 < ρ → ∫ s, K ρ s = 1)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : MemLp F p ((volume : Measure ℝ).prod (torusMeasure d))) :
    Tendsto (fun ρ => eLpNorm
      (fun z : ℝ × UnitAddTorus (Fin d) => (∫ s, K ρ s * F (z.1 - s, z.2)) - F z) p
      ((volume : Measure ℝ).prod (torusMeasure d))) (𝓝[>] 0) (𝓝 0) := by
  let μprod : Measure (ℝ × UnitAddTorus (Fin d)) := (volume : Measure ℝ).prod (torusMeasure d)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_real : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  let F₀ : ℝ × UnitAddTorus (Fin d) → ℝ := hF.aestronglyMeasurable.mk F
  have hF₀_meas : Measurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF₀_ae : F =ᵐ[μprod] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF_x_ae : ∀ᵐ x ∂torusMeasure d, (fun t => F (t, x)) =ᵐ[volume] fun t => F₀ (t, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF₀_ae)
  let φ : UnitAddTorus (Fin d) → ℝ≥0∞ := fun x => ∫⁻ t, ‖F₀ (t, x)‖ₑ ^ p.toReal ∂volume
  have hφ_int : ∫⁻ x, φ x ∂torusMeasure d = eLpNorm F p μprod ^ p.toReal := by
    rw [eLpNorm_congr_ae hF₀_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
        hF₀_meas.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact (lintegral_prod_symm _ (hF₀_meas.enorm.pow_const p.toReal).aemeasurable).symm
  have hφ_ne_top : ∫⁻ x, φ x ∂torusMeasure d ≠ ⊤ := by
    rw [hφ_int]
    exact ENNReal.rpow_ne_top_of_nonneg hp_pos.le hF.eLpNorm_lt_top.ne
  have hφ_meas : Measurable φ := (hF₀_meas.enorm.pow_const p.toReal).lintegral_prod_left'
  have hφ_ae_lt : ∀ᵐ x ∂torusMeasure d, φ x < ⊤ := ae_lt_top hφ_meas hφ_ne_top
  let moll₀ (ρ : ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ := ∫ s, K ρ s * F₀ (z.1 - s, z.2)
  have hmoll₀_meas : ∀ ρ, 0 < ρ → Measurable (moll₀ ρ) := fun ρ hρ =>
    (((((hK_cont ρ hρ).measurable.comp continuous_snd.measurable).mul
      (hF₀_meas.comp ((measurable_fst.comp measurable_fst |>.sub measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))).stronglyMeasurable).integral_prod_right').measurable
  let sliceErr (ρ : ℝ) (x : UnitAddTorus (Fin d)) : ℝ≥0∞ :=
    ∫⁻ t, ‖moll₀ ρ (t, x) - F₀ (t, x)‖ₑ ^ p.toReal ∂volume
  have h_eLp_eq : ∀ ρ, 0 < ρ →
      eLpNorm (fun z : ℝ × UnitAddTorus (Fin d) => (∫ s, K ρ s * F (z.1 - s, z.2)) - F z) p μprod ^
          p.toReal =
        ∫⁻ x, sliceErr ρ x ∂torusMeasure d := fun ρ hρ => by
    have hTF_eq : (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s, K ρ s * F (z.1 - s, z.2)) =ᵐ[μprod]
        moll₀ ρ := by
      filter_upwards [ae_shift_eq hF₀_ae] with z hz
      exact integral_congr_ae (hz.mono fun s hs => by simp [hs])
    have h_diff_eq : (fun z => (∫ s, K ρ s * F (z.1 - s, z.2)) - F z) =ᵐ[μprod]
        fun z => moll₀ ρ z - F₀ z := hTF_eq.sub hF₀_ae
    have hm_sub : Measurable (fun z => moll₀ ρ z - F₀ z) := (hmoll₀_meas ρ hρ).sub hF₀_meas
    rw [eLpNorm_congr_ae h_diff_eq,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm_sub.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact lintegral_prod_symm _ (hm_sub.enorm.pow_const p.toReal).aemeasurable
  have h_x_memLp : ∀ᵐ x ∂torusMeasure d, MemLp (fun t => F (t, x)) p volume ∧
      (fun t => F (t, x)) =ᵐ[volume] (fun t => F₀ (t, x)) ∧
      eLpNorm (fun t => F (t, x)) p volume ^ p.toReal = φ x := by
    filter_upwards [hF_x_ae, hφ_ae_lt] with x hfx hφx
    have hF₀x_sm : AEStronglyMeasurable (fun t => F₀ (t, x)) volume :=
      (hF₀_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have heLp : eLpNorm (fun t => F (t, x)) p volume ^ p.toReal = φ x := by
      rw [eLpNorm_congr_ae hfx, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hF₀x_sm,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact ⟨by rwa [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos hp_pos, heLp], hfx, heLp⟩
  have h_slice_norm : ∀ ρ, 0 < ρ → ∀ x : UnitAddTorus (Fin d),
      (fun t => F (t, x)) =ᵐ[volume] (fun t => F₀ (t, x)) →
      sliceErr ρ x = eLpNorm (fun t =>
        (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r => F (r, x))) t - F (t, x))
        p volume ^ p.toReal := fun ρ hρ x hfx => by
    have hmoll_eq : ∀ t : ℝ, moll₀ ρ (t, x) =
        (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r => F (r, x))) t := fun t => by
      rw [convolution_def]
      refine integral_congr_ae ?_
      filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hfx]
        with s hs
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hs]
    have hae : (fun t => moll₀ ρ (t, x) - F₀ (t, x)) =ᵐ[volume]
        fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r => F (r, x))) t - F (t, x) :=
      hfx.symm.mono fun t ht => by simp only [hmoll_eq t, ht]
    have hsm : Measurable (fun t => moll₀ ρ (t, x) - F₀ (t, x)) :=
      ((hmoll₀_meas ρ hρ).comp (measurable_id.prodMk measurable_const)).sub
        (hF₀_meas.comp (measurable_id.prodMk measurable_const))
    dsimp only [sliceErr]
    rw [eLpNorm_congr_ae hae.symm, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
        hsm.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  let bound : UnitAddTorus (Fin d) → ℝ≥0∞ := fun x => 2 ^ p.toReal * φ x
  have h_meas_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), AEMeasurable (sliceErr ρ) (torusMeasure d) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (((hmoll₀_meas ρ hρ).sub hF₀_meas).enorm.pow_const
      p.toReal).lintegral_prod_left'.aemeasurable
  have h_bound_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂torusMeasure d, sliceErr ρ x ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hkc : HasCompactSupport (K ρ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((hK_supp ρ hρ).trans Ioo_subset_Icc_self)
    obtain ⟨hk1, hk1_norm⟩ := memLp_one_compact_cont (hK_cont ρ hρ) hkc
    have hk_int1 : eLpNorm (K ρ) 1 volume = 1 := by
      rw [hk1_norm, integral_congr_ae (Eventually.of_forall fun s =>
        abs_of_nonneg (hK_nonneg ρ hρ s)), hK_int ρ hρ, ENNReal.ofReal_one]
    filter_upwards [h_x_memLp] with x ⟨hFx, hfx, heLp⟩
    rw [h_slice_norm ρ hρ x hfx]
    have hy := (young_convolution (p := 1) (q := p) (r := p) (le_refl _) hp (by simp) hk1 hFx)
    rw [hk_int1, one_mul] at hy
    have htri : eLpNorm (fun t => (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun r => F (r, x))) t - F (t, x)) p volume ≤ 2 * eLpNorm (fun t => F (t, x)) p volume :=
      (eLpNorm_sub_le hp).trans (by rw [two_mul]; exact add_le_add hy.2.2 le_rfl)
    have h_pow := ENNReal.rpow_le_rpow htri hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, heLp] at h_pow
    exact h_pow
  have h_fin : ∫⁻ x, bound x ∂torusMeasure d ≠ ⊤ := by
    rw [lintegral_const_mul _ hφ_meas]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by norm_num)) hφ_ne_top
  have h_lim : ∀ᵐ x ∂torusMeasure d, Tendsto (fun ρ => sliceErr ρ x) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h_x_memLp] with x ⟨hFx, hfx, _⟩
    have h1D := tendsto_eLpNorm_conv_kernel_sub hp hp_top K hK_cont hK_supp hK_nonneg hK_int hFx
    have hpow :=
      ((ENNReal.continuous_rpow_const : Continuous fun x : ℝ≥0∞ => x ^ p.toReal).tendsto 0).comp
        h1D
    rw [ENNReal.zero_rpow_of_pos hp_pos] at hpow
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (h_slice_norm ρ hρ x hfx).symm
  have h_dom :=
    ((ENNReal.continuous_rpow_const :
        Continuous fun x : ℝ≥0∞ => x ^ (1 / p.toReal)).tendsto 0).comp
      (by simpa only [lintegral_zero] using
        tendsto_lintegral_filter_of_dominated_convergence' bound h_meas_ev h_bound_ev h_fin h_lim)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at h_dom
  refine h_dom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Function.comp_apply, ← h_eLp_eq ρ hρ, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
    ENNReal.rpow_one]

private lemma tendsto_eLpNorm_cylinderTimeMollify_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (moll : ℝ → (ℝ × UnitAddTorus (Fin d) → ℝ) → ℝ × UnitAddTorus (Fin d) → ℝ)
    (K : ℝ → ℝ → ℝ) (hK_cont : ∀ ρ, 0 < ρ → Continuous (K ρ))
    (hK_supp : ∀ ρ, 0 < ρ → tsupport (K ρ) ⊆ Ioo (-ρ) ρ)
    (hK_nonneg : ∀ ρ, 0 < ρ → ∀ s, 0 ≤ K ρ s)
    (hK_int : ∀ ρ, 0 < ρ → ∫ s, K ρ s = 1)
    (hmoll : ∀ ρ z, moll ρ f z = ∫ s, K ρ s * cylinderZeroExtend T f (z.1 - s, z.2)) :
    Tendsto (fun ρ => eLpNorm (fun z => moll ρ f z - f z) p (cylinderMeasure d T))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf_ext, -⟩ := memLp_cylinderZeroExtend hf
  have h := tendsto_eLpNorm_cylinderTimeConv_sub hp hp_top K hK_cont hK_supp hK_nonneg hK_int hf_ext
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ _
  have h_eq : (fun z => moll ρ f z - f z) =ᵐ[cylinderMeasure d T]
      fun z => (∫ s, K ρ s * cylinderZeroExtend T f (z.1 - s, z.2)) -
        cylinderZeroExtend T f z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with z hz
    rw [hmoll ρ z]
    simp [cylinderZeroExtend, zeroExtendTime, hz]
  rw [eLpNorm_congr_ae h_eq, cylinderMeasure_eq_prod_restrict]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- `L^p` convergence (`1 ≤ p < ∞`) on `(0, T) × 𝕋^d` for `cylinderForwardTimeMollify` as
`ρ → 0⁺`. -/
theorem tendsto_eLpNorm_cylinderForwardTimeMollify_sub {d : ℕ} (ψ : OneSidedTimeKernel)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    Tendsto (fun ρ => eLpNorm (fun z => cylinderForwardTimeMollify ψ ρ T f z - f z)
      p (cylinderMeasure d T)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_cylinderTimeMollify_sub hp hp_top hf (fun ρ => cylinderForwardTimeMollify ψ ρ T)
    ψ.scaled (fun ρ _ => (ψ.scaled_contDiff ρ).continuous)
    (fun ρ hρ => (ψ.tsupport_scaled_subset hρ).trans (Ioo_subset_Ioo_left (by linarith)))
    (fun ρ hρ => ψ.scaled_nonneg hρ) (fun ρ hρ => ψ.integral_scaled hρ)
    fun ρ z => conv_eq_timeConv_cylinderZeroExtend (ψ.scaled ρ) T f z

/-- `L^p` convergence (`1 ≤ p < ∞`) on `(0, T) × 𝕋^d` for `cylinderBackwardTimeMollify` as
`ρ → 0⁺`. -/
theorem tendsto_eLpNorm_cylinderBackwardTimeMollify_sub {d : ℕ} (ψ : OneSidedTimeKernel)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    Tendsto (fun ρ => eLpNorm (fun z => cylinderBackwardTimeMollify ψ ρ T f z - f z)
      p (cylinderMeasure d T)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_cylinderTimeMollify_sub hp hp_top hf (fun ρ => cylinderBackwardTimeMollify ψ ρ T)
    ψ.reflected (fun ρ _ => (ψ.reflected_contDiff ρ).continuous)
    (fun ρ hρ => (ψ.tsupport_reflected_subset hρ).trans (Ioo_subset_Ioo_right (by linarith)))
    (fun ρ hρ => ψ.reflected_nonneg hρ) (fun ρ hρ => ψ.integral_reflected hρ)
    fun ρ z => conv_eq_timeConv_cylinderZeroExtend (ψ.reflected ρ) T f z

private lemma eLpNorm_deriv_cylinder_kernel_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T))
    (moll : (ℝ → ℝ) → ℝ → ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hmoll : ∀ x, Integrable (fun t => f (t, x)) (volume.restrict (Ioo 0 T)) → ∀ t,
      deriv (moll (fun s => f (s, x))) t =
        (deriv k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          zeroExtendTime T (fun s => f (s, x))) t) :
    MemLp (fun z => deriv (moll (fun s => f (s, z.2))) z.1) p (cylinderMeasure d T) ∧
      eLpNorm (fun z => deriv (moll (fun s => f (s, z.2))) z.1) p (cylinderMeasure d T) ≤
        ENNReal.ofReal (∫ t, |deriv k t|) * eLpNorm f p (cylinderMeasure d T) := by
  obtain ⟨hf_ext, hf_eq⟩ := memLp_cylinderZeroExtend hf
  have h := memLp_and_eLpNorm_timeConv_le hp (hk.continuous_deriv (by simp)) hkc.deriv hf_ext
  rw [hf_eq] at h
  have h_ae : (fun z => deriv (moll (fun s => f (s, z.2))) z.1) =ᵐ[cylinderMeasure d T]
      fun z => ∫ s, deriv k s * cylinderZeroExtend T f (z.1 - s, z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hf.integrable hp).prod_left_ae]
      with z hzx
    rw [hmoll z.2 hzx z.1, conv_eq_timeConv_cylinderZeroExtend]
  have hmono : cylinderMeasure d T ≤ (volume : Measure ℝ).prod (torusMeasure d) := by
    rw [cylinderMeasure_eq_prod_restrict]
    exact Measure.restrict_le_self
  have hmem : MemLp (fun z => deriv (moll (fun s => f (s, z.2))) z.1) p (cylinderMeasure d T) :=
    (h.1.mono_measure hmono).ae_eq h_ae.symm
  have hbd : eLpNorm (fun z => deriv (moll (fun s => f (s, z.2))) z.1) p (cylinderMeasure d T) ≤
      ENNReal.ofReal (∫ t, |deriv k t|) * eLpNorm f p (cylinderMeasure d T) := by
    rw [eLpNorm_congr_ae h_ae]
    exact (eLpNorm_mono_measure _ hmono).trans h.2
  exact ⟨hmem, hbd⟩

/-- Time-derivative `L^p` bound (`1 ≤ p ≤ ∞`) on `(0, T) × 𝕋^d` for
`cylinderForwardTimeMollify`. -/
theorem eLpNorm_deriv_cylinderForwardTimeMollify_le {d : ℕ} (ψ : OneSidedTimeKernel)
    {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun z => deriv (fun t => cylinderForwardTimeMollify ψ ρ T f (t, z.2)) z.1)
        p (cylinderMeasure d T) ∧
      eLpNorm (fun z => deriv (fun t => cylinderForwardTimeMollify ψ ρ T f (t, z.2)) z.1)
          p (cylinderMeasure d T) ≤
        ENNReal.ofReal ((∫ t, |deriv ψ t|) / ρ) * eLpNorm f p (cylinderMeasure d T) := by
  simpa [ψ.integral_abs_deriv_scaled hρ, cylinderForwardTimeMollify] using
    eLpNorm_deriv_cylinder_kernel_le hp hf (forwardTimeMollify ψ ρ T) (ψ.scaled ρ)
      (ψ.scaled_contDiff ρ) (ψ.hasCompactSupport_scaled hρ)
      fun _ hfx t => (hasDerivAt_forwardTimeMollify ψ hρ T hfx t).deriv

/-- Time-derivative `L^p` bound (`1 ≤ p ≤ ∞`) on `(0, T) × 𝕋^d` for
`cylinderBackwardTimeMollify`. -/
theorem eLpNorm_deriv_cylinderBackwardTimeMollify_le {d : ℕ} (ψ : OneSidedTimeKernel)
    {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ≥0∞} (hp : 1 ≤ p) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun z => deriv (fun t => cylinderBackwardTimeMollify ψ ρ T f (t, z.2)) z.1)
        p (cylinderMeasure d T) ∧
      eLpNorm (fun z => deriv (fun t => cylinderBackwardTimeMollify ψ ρ T f (t, z.2)) z.1)
          p (cylinderMeasure d T) ≤
        ENNReal.ofReal ((∫ t, |deriv ψ t|) / ρ) * eLpNorm f p (cylinderMeasure d T) := by
  simpa [ψ.integral_abs_deriv_reflected hρ, cylinderBackwardTimeMollify] using
    eLpNorm_deriv_cylinder_kernel_le hp hf (backwardTimeMollify ψ ρ T) (ψ.reflected ρ)
      (ψ.reflected_contDiff ρ) (ψ.hasCompactSupport_reflected hρ)
      fun _ hfx t => (hasDerivAt_backwardTimeMollify ψ hρ T hfx t).deriv

end

end AnalysisBase.TimeSpaces.OneSidedMollifier
