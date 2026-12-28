/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVTimeMarginal
import AnalysisBase.BoundedVariation.DomBVSlices

/-!
# The time Green identity at an intermediate time, with a time-dependent test

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat` and a `C¹` function `φ` of `(t, x)` (not a function
of `x` only), the slice moment `m_φ(a) = ∫_Ω u(a,x) φ(a,x) dx` satisfies, for almost every
`a ∈ (0,T)`,
`m_φ(a) = ∫_Ω u0 φ(0,·) + ∫∫_{t ≤ a} u ∂ₜφ + ∫_{t ≤ a} φ dτ`
(`HasDomBV.moment_initial_T_ae`), and the exceptional set can be taken independent of `φ`
(`HasDomBV.moment_initial_T_all_ae`).

This is the version of `HasDomBV.moment_initial_ae` (box: `HasBoxBV.moment_initial_ae`) for a
time-dependent test. The proof is the same (the time Green identity tested with
`ramp((t - a)/ε) φ(t,x)`, then `ε → 0` at a Lebesgue point of `m_φ`), with the extra term
`∫∫ u ramp ∂ₜφ → ∫∫_{t ≤ a} u ∂ₜφ`. The independence of `φ` is new: it uses a countable
`C¹`-dense family of tests (`domBV_exists_countable_C1_dense`) and the continuity of both sides for
the `C¹` topology.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped Topology ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Time

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ} {φ : ℝ × E → ℝ}

/-- The slice moment `r ↦ ∫_Ω u(r,x) φ(r,x) dx` against a time-dependent test. -/
def domBVMomentT (μ : Measure E) (Ω : Set E) (u φ : ℝ × E → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Ω, u (r, x) * φ (r, x) ∂μ

/-- The moments against a continuous test are integrable in time. -/
theorem domBV_integrable_momentT (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hu : Integrable u (domCylinderMeasure Ω μ T)) (hφ : Continuous φ) :
    Integrable (domBVMomentT μ Ω u φ) (volume.restrict (Ioo 0 T)) := by
  have hi : Integrable (fun z : ℝ × E => u z * φ z) (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd hu hφ
  rw [domCylinderMeasure_eq_prod] at hi
  exact hi.integral_prod_left

/-- Fubini: the pairing of `u` with `ρ(s) φ(s,x)` over the cylinder is the time integral of the
moment against `ρ`. -/
theorem domBV_integral_cyl_mul_timeT (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hu : Integrable u (domCylinderMeasure Ω μ T)) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hφ : Continuous φ) :
    ∫ z, u z * (ρ z.1 * φ z) ∂domCylinderMeasure Ω μ T =
      ∫ s in Ioo 0 T, ρ s * domBVMomentT μ Ω u φ s := by
  have hi : Integrable (fun z : ℝ × E => u z * (ρ z.1 * φ z)) (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd hu ((hρ.comp continuous_fst).mul hφ)
  rw [domCylinderMeasure_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [domBVMomentT]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- The `t`-derivative of a product `ρ(t) φ(t,x)`. -/
theorem domBV_fderiv_time_mulT {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 1 φ)
    (z : ℝ × E) :
    fderiv ℝ (fun w : ℝ × E => ρ w.1 * φ w) z (1, 0) =
      deriv ρ z.1 * φ z + ρ z.1 * fderiv ℝ φ z (1, 0) := by
  have h1 : HasFDerivAt (fun w : ℝ × E => ρ w.1)
      ((fderiv ℝ ρ z.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) z :=
    (hρ.differentiable one_ne_zero z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable one_ne_zero z).hasFDerivAt
  have h3 : HasFDerivAt (fun w : ℝ × E => ρ w.1 * φ w) _ z := h1.mul h2
  rw [h3.fderiv]
  have hd : fderiv ℝ ρ z.1 1 = deriv ρ z.1 := rfl
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, hd]
  ring

/-- **Limits of pairings against `τ`, time-dependent test.** If `R ε` are continuous, bounded by
`1`, and converge pointwise to a measurable `L` as `ε → 0+`, then
`∫ R ε(s) φ(s,x) dτ → ∫ L(s) φ(s,x) dτ`. -/
theorem tendsto_pairingT (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hφ : Continuous φ)
    {R : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (hRc : ∀ ε, Continuous (R ε)) (hR : ∀ ε t, |R ε t| ≤ 1)
    (hL : Measurable L) (hlim : ∀ t, Tendsto (fun ε => R ε t) (𝓝[>] 0) (𝓝 (L t))) :
    Tendsto (fun ε : ℝ => ∫ᵛ z, (R ε z.1 * φ z) ∂•τ) (𝓝[>] 0)
      (𝓝 (∫ᵛ z, (L z.1 * φ z) ∂•τ)) := by
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hφ.continuousOn
  set j := τ.toJordanDecomposition with hj
  have hvar : τ.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hcyl := h.variation_compl_eq_zero hC
  have hP : j.posPart (domCylinder Ω T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have hM : j.negPart (domCylinder Ω T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have hL1 : ∀ t, |L t| ≤ 1 := fun t => le_of_tendsto' (hlim t).abs fun ε => hR ε t
  have hae : ∀ᵐ z ∂τ.variation, z ∈ domCylinder Ω T := by rw [ae_iff]; exact hcyl
  have hbd : ∀ z ∈ domCylinder Ω T, |φ z| ≤ Cb ⊔ 0 := fun z hz => by
    have := hCb z (domCylinder_subset_Icc Ω T hz)
    rw [Real.norm_eq_abs] at this
    exact this.trans le_sup_left
  have hLi : Integrable (fun z : ℝ × E => L z.1 * φ z) τ.variation := by
    refine Integrable.of_bound ((hL.comp measurable_fst).mul
      hφ.measurable).aestronglyMeasurable (Cb ⊔ 0) ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |L z.1| * |φ z| ≤ 1 * (Cb ⊔ 0) :=
          mul_le_mul (hL1 _) (hbd z hz) (abs_nonneg _) zero_le_one
      _ = Cb ⊔ 0 := one_mul _
  have hRi : ∀ ε, Integrable (fun z : ℝ × E => R ε z.1 * φ z) τ.variation :=
    fun ε => domBV_integrable_variation_of_continuous hbdd hcyl
      ((hRc ε).comp continuous_fst |>.mul hφ)
  have key : ∀ ν : Measure (ℝ × E), IsFiniteMeasure ν →
      ν (domCylinder Ω T)ᶜ = 0 →
      Tendsto (fun ε : ℝ => ∫ z, R ε z.1 * φ z ∂ν) (𝓝[>] 0)
        (𝓝 (∫ z, L z.1 * φ z ∂ν)) := by
    intro ν _ hν
    have hae' : ∀ᵐ z ∂ν, z ∈ domCylinder Ω T := by rw [ae_iff]; exact hν
    refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε z => R ε z.1 * φ z) (f := fun z => L z.1 * φ z)
      (bound := fun _ => Cb ⊔ 0)
      (Eventually.of_forall fun ε =>
        ((hRc ε).comp continuous_fst |>.mul hφ).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ?_) (integrable_const _) ?_
    · filter_upwards [hae'] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |R ε z.1| * |φ z| ≤ 1 * (Cb ⊔ 0) :=
            mul_le_mul (hR ε z.1) (hbd z hz) (abs_nonneg _) zero_le_one
        _ = Cb ⊔ 0 := one_mul _
    · exact Eventually.of_forall fun z => (hlim z.1).mul_const (φ z)
  have eR : ∀ ε : ℝ, ∫ᵛ z, (R ε z.1 * φ z) ∂•τ =
      (∫ z, R ε z.1 * φ z ∂j.posPart) - ∫ z, R ε z.1 * φ z ∂j.negPart := fun ε =>
    integral_signed_eq_jordan τ (hRi ε)
  have eL : ∫ᵛ z, (L z.1 * φ z) ∂•τ =
      (∫ z, L z.1 * φ z ∂j.posPart) - ∫ z, L z.1 * φ z ∂j.negPart :=
    integral_signed_eq_jordan τ hLi
  simp_rw [eR, eL]
  exact (key j.posPart inferInstance hP).sub (key j.negPart inferInstance hM)


/-- **A set integral against a signed measure, bounded by an almost-everywhere bound.** -/
theorem domBV_norm_setIntegral_le {X : Type*} [MeasurableSpace X] (τ : SignedMeasure X)
    {S : Set X} (hS : MeasurableSet S) {h : X → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hb : ∀ᵐ z ∂τ.variation, |h z| ≤ ε) :
    ‖∫ᵛ z in S, h z ∂•τ‖ ≤ ε * (τ.variation univ).toReal := by
  have hb' : ∀ᵐ z ∂(τ.restrict S).variation, ‖h z‖ ≤ ε := by
    rw [VectorMeasure.variation_restrict hS]
    exact ae_restrict_of_ae (hb.mono fun z hz => by rwa [Real.norm_eq_abs])
  have h1 : ‖∫ᵛ z, h z ∂[ContinuousLinearMap.lsmul ℝ ℝ; τ.restrict S]‖ ≤
      ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (τ.restrict S).variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const hb'
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : (τ.restrict S).variation.real univ ≤ (τ.variation univ).toReal := by
    rw [VectorMeasure.variation_restrict hS, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_mono (subset_univ _)
  have h4 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left h2 hε0
  have h5 : 0 ≤ (τ.restrict S).variation.real univ := measureReal_nonneg
  have h6 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
      (τ.restrict S).variation.real univ ≤ ε * 1 * (τ.variation univ).toReal :=
    mul_le_mul h4 h3 h5 (by positivity)
  rw [mul_one] at h6
  exact h1.trans h6

/-- An integral bounded through a pointwise bound by a multiple of an integrable function. -/
theorem domBV_abs_integral_le_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {F w : X → ℝ}
    {ε : ℝ} (hF : ∀ᵐ x ∂ν, |F x| ≤ ε * |w x|) (hw : Integrable w ν) :
    |∫ x, F x ∂ν| ≤ ε * ∫ x, |w x| ∂ν := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hw.abs.const_mul ε)
    (hF.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- The defect of the initial identity of a slice `a`, for a time-dependent test `φ`. -/
def initialDefect (μ : Measure E) (Ω : Set E) (T : ℝ) (u : ℝ × E → ℝ) (u0 : E → ℝ)
    (τ : SignedMeasure (ℝ × E)) (φ : ℝ × E → ℝ) (a : ℝ) : ℝ :=
  domBVMomentT μ Ω u φ a - ((∫ x in Ω, u0 x * φ (0, x) ∂μ) +
    (∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) +
    ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ)

namespace HasDomBV

/-- **Initial identity at a time `a`, time-dependent test.** For `0 ≤ a`, `0 < ε`, `a + ε ≤ T`,
`∫∫ u ramp((t-a)/ε) ∂ₜφ - ∫ ε⁻¹ κ((s-a)/ε) m_φ(s) ds = -∫ ramp((t-a)/ε) φ dτ - ∫_Ω u0 φ(0,·)`. -/
theorem shifted_initial_identity_T (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (haε : a + ε ≤ T) (hφ : ContDiff ℝ 1 φ) :
    (∫ z, u z * (boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0))
        ∂domCylinderMeasure Ω μ T) -
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - a) / ε) * domBVMomentT μ Ω u φ s =
    -(∫ᵛ z, (boxBVRamp ((z.1 - a) / ε) * φ z) ∂•τ) - ∫ x in Ω, u0 x * φ (0, x) ∂μ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((s - a) / ε)) :=
    contDiff_boxBVRamp.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hΨ : ContDiff ℝ 1 (fun w : ℝ × E => boxBVRamp ((w.1 - a) / ε) * φ w) :=
    (hρ.comp contDiff_fst).mul hφ
  have e := h.green_time _ hΨ
  have hT : boxBVRamp ((T - a) / ε) = 0 := boxBVRamp_eq_zero ((one_le_div hε).2 (by linarith))
  have h0 : boxBVRamp ((0 - a) / ε) = 1 :=
    boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, add_zero] at e
  simp_rw [domBV_fderiv_time_mulT hρ hφ, deriv_boxBVRamp_shift] at e
  have hKc : Continuous fun s : ℝ => -(ε⁻¹ * boxBVKernel ((s - a) / ε)) :=
    (continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_id.sub continuous_const).div_const ε))).neg
  have hrc : Continuous fun z : ℝ × E => boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0) :=
    ((contDiff_boxBVRamp.continuous.comp
      ((continuous_fst.sub continuous_const).div_const ε))).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have i1 : Integrable (fun z : ℝ × E => u z * (-(ε⁻¹ * boxBVKernel ((z.1 - a) / ε)) * φ z))
      (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd h.integrable_u ((hKc.comp continuous_fst).mul
      hφ.continuous)
  have i2 : Integrable (fun z : ℝ × E =>
      u z * (boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0))) (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd h.integrable_u hrc
  have hF := domBV_integral_cyl_mul_timeT hC hbdd h.integrable_u hKc hφ.continuous
  have hsplit : ∀ z : ℝ × E, u z * (-(ε⁻¹ * boxBVKernel ((z.1 - a) / ε)) * φ z +
      boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0)) =
      u z * (-(ε⁻¹ * boxBVKernel ((z.1 - a) / ε)) * φ z) +
        u z * (boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0)) := fun z => by ring
  simp_rw [hsplit] at e
  rw [integral_add i1 i2, hF] at e
  have hneg : ∫ s in Ioo 0 T, -(ε⁻¹ * boxBVKernel ((s - a) / ε)) * domBVMomentT μ Ω u φ s =
      -∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - a) / ε) * domBVMomentT μ Ω u φ s := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    ring
  rw [hneg] at e
  linarith

/-- **Initial moment identity, time-dependent test.** For almost every `a ∈ (0,T)` and a `C¹`
function `φ` of `(t, x)`,
`m_φ(a) = ∫_Ω u0 φ(0,·) + ∫∫_{t ≤ a} u ∂ₜφ + ∫_{t ≤ a} φ dτ`. -/
theorem moment_initial_T_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hφ : ContDiff ℝ 1 φ) :
    ∀ᵐ a ∂(volume.restrict (Ioo 0 T)),
      domBVMomentT μ Ω u φ a = (∫ x in Ω, u0 x * φ (0, x) ∂μ) +
        (∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ := by
  set m := domBVMomentT μ Ω u φ with hm
  have hmi : Integrable m (volume.restrict (Ioo 0 T)) :=
    domBV_integrable_momentT hC hbdd h.integrable_u hφ.continuous
  set f : ℝ → ℝ := (Ioo 0 T).indicator m with hf
  have hfl : LocallyIntegrable f volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hmi).locallyIntegrable
  obtain ⟨Ck, hCk⟩ := exists_bound_boxBVKernel
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [boxBV_lebesgue_family hfl] with a ht ham
  have hlim := ht (fun ε s => ε⁻¹ * boxBVKernel ((s - a) / ε)) (fun ε => a + ε / 2) Ck
    (fun ε _ => continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_id.sub continuous_const).div_const ε)))
    (fun ε hε s => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
      exact (mul_le_mul_of_nonneg_left (hCk _) (inv_pos.2 hε).le).trans
        (le_of_eq (by rw [div_eq_inv_mul])))
    (fun ε hε s hs => by
      have : (s - a) / ε ∉ Icc (0 : ℝ) 1 := fun hy => hs (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        have h1 := (le_div_iff₀ hε).1 hy.1
        have h2 := (div_le_one hε).1 hy.2
        constructor <;> linarith)
      rw [boxBVKernel_eq_zero this, mul_zero])
    (fun ε hε => integral_boxBVKernel_scaled hε)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε := hε
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith)
  have hconv : ∀ ε : ℝ, ∫ s, ε⁻¹ * boxBVKernel ((s - a) / ε) * f s =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - a) / ε) * m s := fun ε => by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 T <;> simp [hf, indicator, hs]
  simp_rw [hconv] at hlim
  -- the pairing with `τ`
  have hL : Measurable ((Iic a).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iic
  have hpair := tendsto_pairingT hC hbdd h hφ.continuous (R := fun ε s => boxBVRamp ((s - a) / ε))
    (L := (Iic a).indicator fun _ => (1 : ℝ))
    (fun ε => contDiff_boxBVRamp.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
    (fun ε s => by
      have := boxBVRamp_mem_Icc ((s - a) / ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hL (HasBoxBV.tendsto_ramp_shift a)
  -- the bulk term
  obtain ⟨Cd, hCd⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  have hd : ∀ z ∈ domCylinder Ω T, |fderiv ℝ φ z (1, 0)| ≤ Cd ⊔ 0 := fun z hz => by
    have h1 := hCd z (domCylinder_subset_Icc Ω T hz)
    have h2 : ‖fderiv ℝ φ z (1, 0)‖ ≤ ‖fderiv ℝ φ z‖ * ‖((1 : ℝ), (0 : E))‖ :=
      (fderiv ℝ φ z).le_opNorm _
    have h3 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
    rw [h3, mul_one] at h2
    rw [← Real.norm_eq_abs]
    exact h2.trans (h1.trans le_sup_left)
  have hrc : ∀ ε : ℝ, Continuous fun z : ℝ × E =>
      boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0) := fun ε =>
    (contDiff_boxBVRamp.continuous.comp ((continuous_fst.sub continuous_const).div_const ε)).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hL2 : Tendsto (fun ε : ℝ => ∫ z, u z * (boxBVRamp ((z.1 - a) / ε) *
      fderiv ℝ φ z (1, 0)) ∂domCylinderMeasure Ω μ T) (𝓝[>] 0)
      (𝓝 (∫ z, u z * ((Iic a).indicator (fun _ => (1 : ℝ)) z.1 * fderiv ℝ φ z (1, 0))
        ∂domCylinderMeasure Ω μ T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (bound := fun z => |u z| * (Cd ⊔ 0))
      (Eventually.of_forall fun ε => h.integrable_u.aestronglyMeasurable.mul
        (hrc ε).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ?_) (h.integrable_u.abs.mul_const _) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := boxBVRamp_mem_Icc ((z.1 - a) / ε)
      have hr : |boxBVRamp ((z.1 - a) / ε)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |boxBVRamp ((z.1 - a) / ε)| * |fderiv ℝ φ z (1, 0)| ≤ 1 * (Cd ⊔ 0) :=
            mul_le_mul hr (hd z hz) (abs_nonneg _) zero_le_one
        _ = Cd ⊔ 0 := one_mul _
    · exact Eventually.of_forall fun z =>
        (((HasBoxBV.tendsto_ramp_shift a z.1).mul_const (fderiv ℝ φ z (1, 0))).const_mul (u z))
  have hc0 := (hpair.neg).sub_const (∫ x in Ω, u0 x * φ (0, x) ∂μ)
  have hAB := hL2.sub hlim
  have heq : (fun ε : ℝ => (∫ z, u z * (boxBVRamp ((z.1 - a) / ε) * fderiv ℝ φ z (1, 0))
        ∂domCylinderMeasure Ω μ T) -
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - a) / ε) * m s) =ᶠ[𝓝[>] 0]
      fun ε => -(∫ᵛ z, (boxBVRamp ((z.1 - a) / ε) * φ z) ∂•τ) -
        ∫ x in Ω, u0 x * φ (0, x) ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < T - a by linarith [ham.2])] with ε hε
    exact h.shifted_initial_identity_T hC hbdd ham.1.le hε.1 (by linarith [hε.2]) hφ
  have hu := tendsto_nhds_unique_of_eventuallyEq hAB hc0 heq
  rw [hf, indicator_of_mem ham] at hu
  have hS : ∫ z, u z * ((Iic a).indicator (fun _ => (1 : ℝ)) z.1 * fderiv ℝ φ z (1, 0))
        ∂domCylinderMeasure Ω μ T =
      ∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T := by
    rw [← integral_indicator (measurable_fst measurableSet_Iic)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z.1 ∈ Iic a <;> simp [indicator, hz]
  have hind : (fun z : ℝ × E => (Iic a).indicator (fun _ => (1 : ℝ)) z.1 * φ z) =
      (Prod.fst ⁻¹' Iic a).indicator (fun z => φ z) := by
    ext z
    by_cases hz : z.1 ∈ Iic a <;> simp [indicator, hz]
  rw [hind, VectorMeasure.integral_indicator (measurable_fst measurableSet_Iic), hS] at hu
  linarith

/-- The norm of `fderiv φ z (1,0)` is at most that of `fderiv φ z`. -/
theorem abs_fderiv_time_le (L : ℝ × E →L[ℝ] ℝ) : |L (1, 0)| ≤ ‖L‖ := by
  have h2 : ‖L (1, 0)‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : E))‖ := L.le_opNorm _
  have h3 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
  rw [h3, mul_one] at h2
  rwa [Real.norm_eq_abs] at h2

/-- **Continuity of the initial defect for the `C¹` topology.** If `φ` and `φ'` are `ε`-close in
`C¹` on `[0,T] × closure Ω`, their defects at a slice `a` with `u(a,·) ∈ L¹(Ω)` differ by at most
`ε` times the `L¹` size of the data. -/
theorem initialDefect_sub_le (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {a : ℝ} (ha : a ∈ Ioo 0 T)
    (hua : Integrable (fun x => u (a, x)) (μ.restrict Ω)) {φ φ' : ℝ × E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 φ') {ε : ℝ} (hε0 : 0 ≤ ε)
    (hclose : ∀ z ∈ Icc (0 : ℝ) T ×ˢ closure Ω,
      |φ z - φ' z| ≤ ε ∧ ‖fderiv ℝ φ z - fderiv ℝ φ' z‖ ≤ ε) :
    |initialDefect μ Ω T u u0 τ φ a - initialDefect μ Ω T u u0 τ φ' a| ≤
      ε * ((∫ x in Ω, |u (a, x)| ∂μ) + (∫ x in Ω, |u0 x| ∂μ) +
        (∫ z, |u z| ∂domCylinderMeasure Ω μ T) + (τ.variation univ).toReal) := by
  have hΩ := hC.isOpen_domain
  have hQae : ∀ᵐ z ∂domCylinderMeasure Ω μ T, z ∈ domCylinder Ω T :=
    ae_restrict_mem (measurableSet_domCylinder hΩ)
  have hΩae : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  have hKa : ∀ x ∈ Ω, (a, x) ∈ Icc (0 : ℝ) T ×ˢ closure Ω := fun x hx =>
    ⟨⟨ha.1.le, ha.2.le⟩, subset_closure hx⟩
  have hK0 : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ Icc (0 : ℝ) T ×ˢ closure Ω := fun x hx =>
    ⟨⟨le_rfl, ha.1.le.trans ha.2.le⟩, subset_closure hx⟩
  have cA : ∀ ψ : ℝ × E → ℝ, Continuous ψ → Continuous fun x : E => ψ (a, x) := fun ψ hψ =>
    hψ.comp (continuous_const.prodMk continuous_id)
  have c0 : ∀ ψ : ℝ × E → ℝ, Continuous ψ → Continuous fun x : E => ψ (0, x) := fun ψ hψ =>
    hψ.comp (continuous_const.prodMk continuous_id)
  -- the four differences
  have p1 : |domBVMomentT μ Ω u φ a - domBVMomentT μ Ω u φ' a| ≤
      ε * ∫ x in Ω, |u (a, x)| ∂μ := by
    have i1 := domBV_integrable_restrict_mul_continuous hΩ hbdd hua (cA φ hφ.continuous)
    have i2 := domBV_integrable_restrict_mul_continuous hΩ hbdd hua (cA φ' hφ'.continuous)
    have : domBVMomentT μ Ω u φ a - domBVMomentT μ Ω u φ' a =
        ∫ x in Ω, (u (a, x) * φ (a, x) - u (a, x) * φ' (a, x)) ∂μ := by
      simp only [domBVMomentT]; rw [integral_sub i1 i2]
    rw [this]
    refine domBV_abs_integral_le_mul (w := fun x => u (a, x)) ?_ hua
    filter_upwards [hΩae] with x hx
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hclose _ (hKa x hx)).1 (abs_nonneg _)
  have p2 : |(∫ x in Ω, u0 x * φ (0, x) ∂μ) - ∫ x in Ω, u0 x * φ' (0, x) ∂μ| ≤
      ε * ∫ x in Ω, |u0 x| ∂μ := by
    have i1 := domBV_integrable_restrict_mul_continuous hΩ hbdd h.integrable_u0
      (c0 φ hφ.continuous)
    have i2 := domBV_integrable_restrict_mul_continuous hΩ hbdd h.integrable_u0
      (c0 φ' hφ'.continuous)
    rw [← integral_sub i1 i2]
    refine domBV_abs_integral_le_mul (w := u0) ?_ h.integrable_u0
    filter_upwards [hΩae] with x hx
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hclose _ (hK0 x hx)).1 (abs_nonneg _)
  have p3 : |(∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) -
      ∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ' z (1, 0) ∂domCylinderMeasure Ω μ T| ≤
      ε * ∫ z, |u z| ∂domCylinderMeasure Ω μ T := by
    have i1 := domBV_integrable_mul_continuous hC hbdd h.integrable_u
      ((hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1 : ℝ), (0 : E)))))
    have i2 := domBV_integrable_mul_continuous hC hbdd h.integrable_u
      ((hφ'.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1 : ℝ), (0 : E)))))
    rw [← integral_sub i1.integrableOn i2.integrableOn]
    have hmeas : MeasurableSet (Prod.fst ⁻¹' Iic a : Set (ℝ × E)) :=
      measurable_fst measurableSet_Iic
    refine (domBV_abs_integral_le_mul (w := fun z => u z) (ε := ε) ?_
      h.integrable_u.restrict).trans ?_
    · filter_upwards [ae_restrict_of_ae hQae] with z hz
      have hz' := hclose z (domCylinder_subset_Icc Ω T hz)
      rw [← mul_sub, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have : fderiv ℝ φ z (1, 0) - fderiv ℝ φ' z (1, 0) =
          (fderiv ℝ φ z - fderiv ℝ φ' z) (1, 0) := rfl
      rw [this]
      exact (abs_fderiv_time_le _).trans hz'.2
    · refine mul_le_mul_of_nonneg_left ?_ hε0
      exact setIntegral_le_integral h.integrable_u.abs (Eventually.of_forall fun z => abs_nonneg _)
  have p4 : |(∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ) - ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ' z ∂•τ| ≤
      ε * (τ.variation univ).toReal := by
    have hmeas : MeasurableSet (Prod.fst ⁻¹' Iic a : Set (ℝ × E)) :=
      measurable_fst measurableSet_Iic
    have hi1 := (h.integrable_test hC hbdd hφ.continuous).integrableOn (s := Prod.fst ⁻¹' Iic a)
    have hi2 := (h.integrable_test hC hbdd hφ'.continuous).integrableOn (s := Prod.fst ⁻¹' Iic a)
    rw [← VectorMeasure.integral_fun_sub hi1 hi2, ← Real.norm_eq_abs]
    refine domBV_norm_setIntegral_le τ hmeas (h := fun z => φ z - φ' z) hε0 ?_
    have hae : ∀ᵐ z ∂τ.variation, z ∈ domCylinder Ω T := by
      rw [ae_iff]; exact h.variation_compl_eq_zero hC
    filter_upwards [hae] with z hz
    exact (hclose z (domCylinder_subset_Icc Ω T hz)).1
  have e : initialDefect μ Ω T u u0 τ φ a - initialDefect μ Ω T u u0 τ φ' a =
      (domBVMomentT μ Ω u φ a - domBVMomentT μ Ω u φ' a) -
      (((∫ x in Ω, u0 x * φ (0, x) ∂μ) - ∫ x in Ω, u0 x * φ' (0, x) ∂μ) +
      ((∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) -
        ∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ' z (1, 0) ∂domCylinderMeasure Ω μ T) +
      ((∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ) - ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ' z ∂•τ)) := by
    simp only [initialDefect]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add p1 ((abs_add_three _ _ _).trans (add_le_add (add_le_add p2 p3) p4))).trans
    (le_of_eq ?_)
  ring

/-- **The initial moment identity, for all `C¹` tests at once.** For almost every `a ∈ (0,T)`,
for every `C¹` function `φ` of `(t, x)`,
`m_φ(a) = ∫_Ω u0 φ(0,·) + ∫∫_{t ≤ a} u ∂ₜφ + ∫_{t ≤ a} φ dτ`. -/
theorem moment_initial_T_all_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ a ∂(volume.restrict (Ioo 0 T)), ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ →
      domBVMomentT μ Ω u φ a = (∫ x in Ω, u0 x * φ (0, x) ∂μ) +
        (∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ := by
  obtain ⟨D, hDc, hDP, hDd⟩ := domBV_exists_countable_C1_dense
    (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact (Icc (0 : ℝ) T ×ˢ closure Ω))
    (fun φ : ℝ × E → ℝ => ContDiff ℝ 1 φ) (fun _ hφ => hφ)
  have hD' : ∀ᵐ a ∂(volume.restrict (Ioo 0 T)), ∀ φ ∈ D,
      domBVMomentT μ Ω u φ a = (∫ x in Ω, u0 x * φ (0, x) ∂μ) +
        (∫ z in Prod.fst ⁻¹' Iic a, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic a, φ z ∂•τ :=
    (ae_ball_iff hDc).mpr fun φ hφ => h.moment_initial_T_ae hC hbdd (hDP φ hφ)
  filter_upwards [hD', h.ae_integrable_slice_u, ae_restrict_mem measurableSet_Ioo] with a haD hua ha
  intro φ hφ
  set M : ℝ := (∫ x in Ω, |u (a, x)| ∂μ) + (∫ x in Ω, |u0 x| ∂μ) +
    (∫ z, |u z| ∂domCylinderMeasure Ω μ T) + (τ.variation univ).toReal with hM
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ ∫ x in Ω, |u (a, x)| ∂μ := integral_nonneg fun x => abs_nonneg _
    have h2 : 0 ≤ ∫ x in Ω, |u0 x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have h3 : 0 ≤ ∫ z, |u z| ∂domCylinderMeasure Ω μ T := integral_nonneg fun x => abs_nonneg _
    have h4 : 0 ≤ (τ.variation univ).toReal := ENNReal.toReal_nonneg
    linarith
  have hdef : initialDefect μ Ω T u u0 τ φ a = 0 := by
    by_contra hne
    have hpos : 0 < |initialDefect μ Ω T u u0 τ φ a| := abs_pos.2 hne
    set ε : ℝ := |initialDefect μ Ω T u u0 τ φ a| / (2 * (M + 1)) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨φ', hφ'D, hφ'⟩ := hDd φ hφ ε hε0
    have h0 : initialDefect μ Ω T u u0 τ φ' a = 0 := by
      simp only [initialDefect]; rw [haD φ' hφ'D]; ring
    have := initialDefect_sub_le hC hbdd h ha hua hφ (hDP φ' hφ'D) hε0.le
      (fun z hz => ⟨(hφ' z hz).1.le, (hφ' z hz).2.le⟩)
    rw [h0, sub_zero] at this
    have h2 : ε * M < |initialDefect μ Ω T u u0 τ φ a| := by
      have h3 : ε * (M + 1) = |initialDefect μ Ω T u u0 τ φ a| / 2 := by
        rw [hε]; field_simp
      nlinarith
    linarith
  simp only [initialDefect] at hdef
  linarith

end HasDomBV

end Time

end

end AnalysisBase.BoundedVariation
