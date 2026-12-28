/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVUnique
import AnalysisBase.BoundedVariation.BoxBVTimeMarginal

/-!
# Moments in time of the BV class on a domain cylinder

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat` and a `C¹` function `χ` of `x`, the spatial moment
`m_χ(s) = ∫_Ω u(s,x) χ(x) dx` is an integrable function of `s ∈ (0,T)`, and, for almost every `t`,

* `HasDomBV.moment_initial_ae`: `m_χ(t) = ∫ u0 χ + ∫_{s ≤ t} χ dτ`;
* `HasDomBV.moment_terminal_ae`: `m_χ(t) = ∫ uEnd χ - ∫_{s ≥ t} χ dτ`.

Mirrors `BoxBVTimeMarginal` (`HasBoxBV.moment_initial_ae`, `HasBoxBV.moment_terminal_ae`). The proof
is identical: the time Green identity is tested with `ramp((s - t)/ε) χ(x)` and `ε → 0` at a
Lebesgue point of `m_χ`. Nothing in the argument uses the geometry of the box: it uses only the
time identity (which has no lateral term) and the product structure of the cylinder measure. The
box ramp, kernel and Lebesgue differentiation lemmas (`boxBVRamp`, `boxBVKernel`,
`boxBV_lebesgue_family`, `HasBoxBV.tendsto_ramp_shift`) are reused unchanged, as they do not
involve the box. Only the bound of `χ` on the cylinder changes: it comes from the compactness of
`closure Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped Topology ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ} {χ : E → ℝ}

/-- The spatial moment `s ↦ ∫_Ω u(s,x) χ(x) dx`. -/
def domBVMoment (μ : Measure E) (Ω : Set E) (u : ℝ × E → ℝ) (χ : E → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ω, u (s, x) * χ x ∂μ

/-- The moments of an integrable function against a continuous test are integrable in time. -/
theorem domBV_integrable_moment (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hu : Integrable u (domCylinderMeasure Ω μ T)) (hχ : Continuous χ) :
    Integrable (domBVMoment μ Ω u χ) (volume.restrict (Ioo 0 T)) := by
  have hi : Integrable (fun z : ℝ × E => u z * χ z.2) (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd hu (hχ.comp continuous_snd)
  rw [domCylinderMeasure_eq_prod] at hi
  exact hi.integral_prod_left

/-- Fubini: the pairing of `u` with `ρ(s) χ(x)` over the cylinder is the time integral of the
moment against `ρ`. -/
theorem domBV_integral_cyl_mul_time (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hu : Integrable u (domCylinderMeasure Ω μ T))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hχ : Continuous χ) :
    ∫ z, u z * (ρ z.1 * χ z.2) ∂domCylinderMeasure Ω μ T =
      ∫ s in Ioo 0 T, ρ s * domBVMoment μ Ω u χ s := by
  have hi : Integrable (fun z : ℝ × E => u z * (ρ z.1 * χ z.2))
      (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd hu
      ((hρ.comp continuous_fst).mul (hχ.comp continuous_snd))
  rw [domCylinderMeasure_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [domBVMoment]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- The `t`-derivative of a product `ρ(t) χ(x)` is `ρ'(t) χ(x)`. -/
theorem domBV_fderiv_time_mul {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hχ : ContDiff ℝ 1 χ)
    (z : ℝ × E) :
    fderiv ℝ (fun w : ℝ × E => ρ w.1 * χ w.2) z (1, 0) = deriv ρ z.1 * χ z.2 := by
  have hφ : ContDiff ℝ 1 (fun w : ℝ × E => ρ w.1 * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have h1 : HasDerivAt (fun s => ρ s * χ z.2) (fderiv ℝ (fun w : ℝ × E =>
      ρ w.1 * χ w.2) z (1, 0)) z.1 := by
    have := (hφ.differentiable one_ne_zero (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s => ρ s * χ z.2) (deriv ρ z.1 * χ z.2) z.1 :=
    ((hρ.differentiable one_ne_zero z.1).hasDerivAt).mul_const _
  exact h1.unique h2

namespace HasDomBV

/-- **Initial identity at a time `t`.** For `0 ≤ t`, `0 < ε`, `t + ε ≤ T`:
`∫ ε⁻¹ κ((s - t)/ε) m_χ(s) ds = ∫ u0 χ + ∫ ramp((s - t)/ε) χ dτ`. -/
theorem shifted_initial_identity (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : 0 < ε) (hεT : t + ε ≤ T) (hχ : ContDiff ℝ 1 χ) :
    ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * domBVMoment μ Ω u χ s =
      (∫ x, u0 x * χ x ∂μ.restrict Ω) +
        ∫ᵛ z, (boxBVRamp ((z.1 - t) / ε) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((s - t) / ε)) :=
    contDiff_boxBVRamp.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × E => boxBVRamp ((w.1 - t) / ε) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have hT : boxBVRamp ((T - t) / ε) = 0 := boxBVRamp_eq_zero ((one_le_div hε).2 (by linarith))
  have h0 : boxBVRamp ((0 - t) / ε) = 1 :=
    boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, add_zero] at e
  simp_rw [domBV_fderiv_time_mul hρ hχ, deriv_boxBVRamp_shift] at e
  have hK : Continuous fun s : ℝ => ε⁻¹ * boxBVKernel ((s - t) / ε) :=
    continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_id.sub continuous_const).div_const ε))
  have hF : ∫ z, u z * ((ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂domCylinderMeasure Ω μ T =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * domBVMoment μ Ω u χ s :=
    domBV_integral_cyl_mul_time hC hbdd h.integrable_u hK hχ.continuous
  have hneg : ∫ z, u z * (-(ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂domCylinderMeasure Ω μ T =
      -(∫ z, u z * ((ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂domCylinderMeasure Ω μ T) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [← hF]
  linarith

/-- **Terminal identity at a time `t`.** For `0 < ε ≤ t ≤ T`:
`∫ ε⁻¹ κ((t - s)/ε) m_χ(s) ds = ∫ uEnd χ - ∫ ramp((t - s)/ε) χ dτ`. -/
theorem shifted_terminal_identity (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {t ε : ℝ} (htT : t ≤ T)
    (hε : 0 < ε) (hεt : ε ≤ t) (hχ : ContDiff ℝ 1 χ) :
    ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * domBVMoment μ Ω u χ s =
      (∫ x, uEnd x * χ x ∂μ.restrict Ω) -
        ∫ᵛ z, (boxBVRamp ((t - z.1) / ε) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((t - s) / ε)) :=
    contDiff_boxBVRamp.comp ((contDiff_const.sub contDiff_id).div_const ε)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × E => boxBVRamp ((t - w.1) / ε) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have h0 : boxBVRamp (t / ε) = 0 := boxBVRamp_eq_zero ((one_le_div hε).2 hεt)
  have hT : boxBVRamp ((t - T) / ε) = 1 :=
    boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, sub_zero] at e
  simp_rw [domBV_fderiv_time_mul hρ hχ, deriv_boxBVRamp_reflect] at e
  have hK : Continuous fun s : ℝ => ε⁻¹ * boxBVKernel ((t - s) / ε) :=
    continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_const.sub continuous_id).div_const ε))
  have hF : ∫ z, u z * ((ε⁻¹ * boxBVKernel ((t - z.1) / ε)) * χ z.2) ∂domCylinderMeasure Ω μ T =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * domBVMoment μ Ω u χ s :=
    domBV_integral_cyl_mul_time hC hbdd h.integrable_u hK hχ.continuous
  rw [← hF]
  linarith


/-- **Limits of pairings against `τ`.** If `R ε` are continuous, bounded by `1`, and converge
pointwise to a measurable `L` as `ε → 0+`, then `∫ R ε(s) χ(x) dτ → ∫ L(s) χ(x) dτ`. -/
theorem tendsto_pairing (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hχ : Continuous χ)
    {R : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (hRc : ∀ ε, Continuous (R ε)) (hR : ∀ ε t, |R ε t| ≤ 1)
    (hL : Measurable L) (hlim : ∀ t, Tendsto (fun ε => R ε t) (𝓝[>] 0) (𝓝 (L t))) :
    Tendsto (fun ε : ℝ => ∫ᵛ z, (R ε z.1 * χ z.2) ∂•τ) (𝓝[>] 0)
      (𝓝 (∫ᵛ z, (L z.1 * χ z.2) ∂•τ)) := by
  obtain ⟨Cb, hCb⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hχ.continuousOn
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
  have hbd : ∀ z ∈ domCylinder Ω T, |χ z.2| ≤ Cb ⊔ 0 := fun z hz => by
    have := hCb z.2 (subset_closure hz.2)
    rw [Real.norm_eq_abs] at this
    exact this.trans le_sup_left
  have hLi : Integrable (fun z : ℝ × E => L z.1 * χ z.2) τ.variation := by
    refine Integrable.of_bound ((hL.comp measurable_fst).mul
      (hχ.measurable.comp measurable_snd)).aestronglyMeasurable (Cb ⊔ 0) ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |L z.1| * |χ z.2| ≤ 1 * (Cb ⊔ 0) :=
          mul_le_mul (hL1 _) (hbd z hz) (abs_nonneg _) zero_le_one
      _ = Cb ⊔ 0 := one_mul _
  have hRi : ∀ ε, Integrable (fun z : ℝ × E => R ε z.1 * χ z.2) τ.variation :=
    fun ε => domBV_integrable_variation_of_continuous hbdd hcyl
      ((hRc ε).comp continuous_fst |>.mul (hχ.comp continuous_snd))
  have key : ∀ ν : Measure (ℝ × E), IsFiniteMeasure ν →
      ν (domCylinder Ω T)ᶜ = 0 →
      Tendsto (fun ε : ℝ => ∫ z, R ε z.1 * χ z.2 ∂ν) (𝓝[>] 0)
        (𝓝 (∫ z, L z.1 * χ z.2 ∂ν)) := by
    intro ν _ hν
    have hae' : ∀ᵐ z ∂ν, z ∈ domCylinder Ω T := by rw [ae_iff]; exact hν
    refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε z => R ε z.1 * χ z.2) (f := fun z => L z.1 * χ z.2)
      (bound := fun _ => Cb ⊔ 0)
      (Eventually.of_forall fun ε =>
        ((hRc ε).comp continuous_fst |>.mul (hχ.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ?_) (integrable_const _) ?_
    · filter_upwards [hae'] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |R ε z.1| * |χ z.2| ≤ 1 * (Cb ⊔ 0) :=
            mul_le_mul (hR ε z.1) (hbd z hz) (abs_nonneg _) zero_le_one
        _ = Cb ⊔ 0 := one_mul _
    · exact Eventually.of_forall fun z => (hlim z.1).mul_const (χ z.2)
  have eR : ∀ ε : ℝ, ∫ᵛ z, (R ε z.1 * χ z.2) ∂•τ =
      (∫ z, R ε z.1 * χ z.2 ∂j.posPart) - ∫ z, R ε z.1 * χ z.2 ∂j.negPart := fun ε =>
    integral_signed_eq_jordan τ (hRi ε)
  have eL : ∫ᵛ z, (L z.1 * χ z.2) ∂•τ =
      (∫ z, L z.1 * χ z.2 ∂j.posPart) - ∫ z, L z.1 * χ z.2 ∂j.negPart :=
    integral_signed_eq_jordan τ hLi
  simp_rw [eR, eL]
  exact (key j.posPart inferInstance hP).sub (key j.negPart inferInstance hM)


/-- **Initial moment identity.** For almost every `t ∈ (0,T)` and every `C¹` test `χ`,
`∫_Ω u(t,x) χ(x) dx = ∫_Ω u0 χ + ∫_{s ≤ t} χ(x) dτ(s,x)`. -/
theorem moment_initial_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      domBVMoment μ Ω u χ t = (∫ x, u0 x * χ x ∂μ.restrict Ω) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic t, χ z.2 ∂•τ := by
  set m := domBVMoment μ Ω u χ with hm
  have hmi : Integrable m (volume.restrict (Ioo 0 T)) :=
    domBV_integrable_moment hC hbdd h.integrable_u hχ.continuous
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [moment_initial_scalar_ae hmi] with t ht htm
  have hL : Measurable ((Iic t).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iic
  have hpair := h.tendsto_pairing hC hbdd hχ.continuous (R := fun ε s => boxBVRamp ((s - t) / ε))
    (L := (Iic t).indicator fun _ => (1 : ℝ))
    (fun ε => contDiff_boxBVRamp.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
    (fun ε s => by
      have := boxBVRamp_mem_Icc ((s - t) / ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hL (HasBoxBV.tendsto_ramp_shift t)
  have hpair' := hpair.const_add (∫ x, u0 x * χ x ∂μ.restrict Ω)
  have heq : (fun ε : ℝ => ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * m s) =ᶠ[𝓝[>] 0]
      fun ε => (∫ x, u0 x * χ x ∂μ.restrict Ω) +
        ∫ᵛ z, (boxBVRamp ((z.1 - t) / ε) * χ z.2) ∂•τ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < T - t by linarith [htm.2])] with ε hε
    exact h.shifted_initial_identity hC hbdd htm.1.le hε.1 (by linarith [hε.2]) hχ
  have hu := ht htm hpair' heq
  have hind : (fun z : ℝ × E => (Iic t).indicator (fun _ => (1 : ℝ)) z.1 * χ z.2) =
      (Prod.fst ⁻¹' Iic t).indicator (fun z => χ z.2) := by
    ext z
    by_cases hz : z.1 ∈ Iic t <;> simp [indicator, hz]
  rw [hind, VectorMeasure.integral_indicator (measurable_fst measurableSet_Iic)] at hu
  exact hu

/-- **Terminal moment identity.** For almost every `t ∈ (0,T)` and every `C¹` test `χ`,
`∫_Ω u(t,x) χ(x) dx = ∫_Ω uEnd χ - ∫_{s ≥ t} χ(x) dτ(s,x)`. -/
theorem moment_terminal_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      domBVMoment μ Ω u χ t = (∫ x, uEnd x * χ x ∂μ.restrict Ω) -
        ∫ᵛ z in Prod.fst ⁻¹' Ici t, χ z.2 ∂•τ := by
  set m := domBVMoment μ Ω u χ with hm
  have hmi : Integrable m (volume.restrict (Ioo 0 T)) :=
    domBV_integrable_moment hC hbdd h.integrable_u hχ.continuous
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [moment_terminal_scalar_ae hmi] with t ht htm
  have hL : Measurable ((Ici t).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ici
  have hpair := h.tendsto_pairing hC hbdd hχ.continuous (R := fun ε s => boxBVRamp ((t - s) / ε))
    (L := (Ici t).indicator fun _ => (1 : ℝ))
    (fun ε => contDiff_boxBVRamp.continuous.comp ((continuous_const.sub continuous_id).div_const ε))
    (fun ε s => by
      have := boxBVRamp_mem_Icc ((t - s) / ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hL (HasBoxBV.tendsto_ramp_reflect t)
  have hpair' := hpair.const_sub (∫ x, uEnd x * χ x ∂μ.restrict Ω)
  have heq : (fun ε : ℝ => ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * m s) =ᶠ[𝓝[>] 0]
      fun ε => (∫ x, uEnd x * χ x ∂μ.restrict Ω) -
        ∫ᵛ z, (boxBVRamp ((t - z.1) / ε) * χ z.2) ∂•τ := by
    filter_upwards [Ioo_mem_nhdsGT htm.1] with ε hε
    exact h.shifted_terminal_identity hC hbdd htm.2.le hε.1 hε.2.le hχ
  have hu := ht htm hpair' heq
  have hind : (fun z : ℝ × E => (Ici t).indicator (fun _ => (1 : ℝ)) z.1 * χ z.2) =
      (Prod.fst ⁻¹' Ici t).indicator (fun z => χ z.2) := by
    ext z
    by_cases hz : z.1 ∈ Ici t <;> simp [indicator, hz]
  rw [hind, VectorMeasure.integral_indicator (measurable_fst measurableSet_Ici)] at hu
  exact hu


end HasDomBV

end Moments

end

end AnalysisBase.BoundedVariation
