/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak

/-!
# `C¹` diffeomorphisms between open sets: change of variables

On a finite-dimensional real normed space `E` with an additive Haar measure `μ`, a `C¹`
diffeomorphism `Ψ` of an open set `U` onto `V`, in the minimal form `C1DiffeoOn Ψ U V`:
`U` open, `Ψ` is `C¹` on `U` and injective there, `Ψ '' U = V`, and `fderiv ℝ Ψ x` is invertible
(`det ≠ 0`) for `x ∈ U`. The inverse function theorem then gives that `V` is open and that
the inverse `h.inv` (the left inverse `Function.invFunOn Ψ U`) is continuous on `V`.

* `C1DiffeoOn.integral_comp`: the change of variables formula
  `∫_U H = ∫_V |det DΨ(Ψ⁻¹ y)|⁻¹ H(Ψ⁻¹ y) dy`, with
  `C1DiffeoOn.integrableOn_comp_iff` for integrability.
* `C1DiffeoOn.measure_preimage_eq_zero`, `C1DiffeoOn.ae_comp`: null sets and almost-everywhere
  statements pull back.
* `C1DiffeoOn.locallyIntegrableOn_comp`: local integrability on `V` pulls back to `U`.
* `C1DiffeoOn.of_leftInverse`: a map with a `C¹` two-sided inverse is a `C1DiffeoOn` (this
  covers involutions).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A `C¹` diffeomorphism of an open set `U` onto `V`**, in the form that is easiest to check:
`Ψ` is `C¹` and injective on the open set `U`, maps it onto `V`, and has invertible derivative
at every point of `U`. Openness of `V` and the continuity of the inverse follow from the
inverse function theorem (`C1DiffeoOn.isOpen_target`, `C1DiffeoOn.continuousOn_inv`). -/
structure C1DiffeoOn (Ψ : E → E) (U V : Set E) : Prop where
  isOpen_source : IsOpen U
  contDiffOn : ContDiffOn ℝ 1 Ψ U
  injOn : InjOn Ψ U
  image_eq : Ψ '' U = V
  det_ne_zero : ∀ x ∈ U, (fderiv ℝ Ψ x).det ≠ 0

namespace C1DiffeoOn

variable {Ψ : E → E} {U V : Set E}

theorem hasFDerivAt (h : C1DiffeoOn Ψ U V) {x : E} (hx : x ∈ U) :
    HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
  (((h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    (h.isOpen_source.mem_nhds hx))).hasFDerivAt

theorem continuousOn (h : C1DiffeoOn Ψ U V) : ContinuousOn Ψ U := h.contDiffOn.continuousOn

theorem continuousOn_fderiv (h : C1DiffeoOn Ψ U V) : ContinuousOn (fderiv ℝ Ψ) U :=
  h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen_source le_rfl

theorem continuousOn_det (h : C1DiffeoOn Ψ U V) :
    ContinuousOn (fun x => (fderiv ℝ Ψ x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn h.continuousOn_fderiv

theorem mapsTo (h : C1DiffeoOn Ψ U V) : MapsTo Ψ U V := fun _ hx =>
  h.image_eq ▸ mem_image_of_mem Ψ hx

theorem bijOn (h : C1DiffeoOn Ψ U V) : BijOn Ψ U V :=
  ⟨h.mapsTo, h.injOn, h.image_eq.symm.subset⟩

/-- `Ψ` maps open subsets of `U` to open sets (inverse function theorem). -/
theorem isOpen_image (h : C1DiffeoOn Ψ U V) {N : Set E} (hNU : N ⊆ U) (hN : IsOpen N) :
    IsOpen (Ψ '' N) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxN, rfl⟩
  have hxU : x ∈ U := hNU hxN
  let f' : E ≃L[ℝ] E := (fderiv ℝ Ψ x).toContinuousLinearEquivOfDetNeZero (h.det_ne_zero x hxU)
  have hf' : HasFDerivAt Ψ (f' : E →L[ℝ] E) x := by
    simpa [f'] using h.hasFDerivAt hxU
  have hcd : ContDiffAt ℝ 1 Ψ x := h.contDiffOn.contDiffAt (h.isOpen_source.mem_nhds hxU)
  let e := hcd.toOpenPartialHomeomorph Ψ hf' one_ne_zero
  have hxe : x ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have := e.map_nhds_eq hxe
  have hcoe : (e : E → E) = Ψ := rfl
  rw [hcoe] at this
  rw [← this]
  exact image_mem_map (hN.mem_nhds hxN)

theorem isOpen_target (h : C1DiffeoOn Ψ U V) : IsOpen V :=
  h.image_eq ▸ h.isOpen_image subset_rfl h.isOpen_source

/-- The inverse of `Ψ`: the left inverse `Function.invFunOn Ψ U`. -/
def inv (_h : C1DiffeoOn Ψ U V) : E → E := Function.invFunOn Ψ U

theorem inv_mem (h : C1DiffeoOn Ψ U V) {y : E} (hy : y ∈ V) : h.inv y ∈ U :=
  Function.invFunOn_mem (by simpa [← h.image_eq] using hy)

theorem apply_inv (h : C1DiffeoOn Ψ U V) {y : E} (hy : y ∈ V) : Ψ (h.inv y) = y :=
  Function.invFunOn_eq (by simpa [← h.image_eq] using hy)

theorem inv_apply (h : C1DiffeoOn Ψ U V) {x : E} (hx : x ∈ U) : h.inv (Ψ x) = x :=
  h.injOn.leftInvOn_invFunOn hx

theorem continuousOn_inv (h : C1DiffeoOn Ψ U V) : ContinuousOn h.inv V := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  intro N hN
  have hx : h.inv y ∈ U := h.inv_mem hy
  obtain ⟨N0, hN0N, hN0o, hxN0⟩ := mem_nhds_iff.1 hN
  set N1 := N0 ∩ U with hN1
  have hN1o : IsOpen N1 := hN0o.inter h.isOpen_source
  have hopen : IsOpen (Ψ '' N1) := h.isOpen_image inter_subset_right hN1o
  have hyN : y ∈ Ψ '' N1 := ⟨h.inv y, ⟨hxN0, hx⟩, h.apply_inv hy⟩
  refine Filter.mem_map.2 (mem_of_superset (hopen.mem_nhds hyN) ?_)
  rintro _ ⟨x', hx', rfl⟩
  have : h.inv (Ψ x') = x' := h.inv_apply hx'.2
  rw [mem_preimage, this]
  exact hN0N hx'.1

/-! ### Change of variables -/

section ChangeOfVariables

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Jacobian weight on `V`: `|det DΨ(Ψ⁻¹ y)|⁻¹`. -/
def jac (h : C1DiffeoOn Ψ U V) (y : E) : ℝ := |(fderiv ℝ Ψ (h.inv y)).det|⁻¹

theorem jac_pos (h : C1DiffeoOn Ψ U V) {y : E} (hy : y ∈ V) : 0 < h.jac y :=
  inv_pos.2 (abs_pos.2 (h.det_ne_zero _ (h.inv_mem hy)))

theorem continuousOn_jac (h : C1DiffeoOn Ψ U V) : ContinuousOn h.jac V := by
  refine ContinuousOn.inv₀ (continuous_abs.comp_continuousOn ?_) fun y hy => ?_
  · exact h.continuousOn_det.comp h.continuousOn_inv fun y hy => h.inv_mem hy
  · exact abs_ne_zero.2 (h.det_ne_zero _ (h.inv_mem hy))

theorem abs_det_mul_jac (h : C1DiffeoOn Ψ U V) {x : E} (hx : x ∈ U) :
    |(fderiv ℝ Ψ x).det| * h.jac (Ψ x) = 1 := by
  have := h.det_ne_zero x hx
  simp [jac, h.inv_apply hx, this]

theorem hasFDerivWithinAt_aux (h : C1DiffeoOn Ψ U V) {s : Set E} (hs : s ⊆ U) :
    ∀ x ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) s x := fun _ hx =>
  (h.hasFDerivAt (hs hx)).hasFDerivWithinAt

/-- **Change of variables formula** on `U`: for every `H`,
`∫_U H = ∫_V |det DΨ(Ψ⁻¹ y)|⁻¹ • H(Ψ⁻¹ y) dy`. -/
theorem integral_comp (h : C1DiffeoOn Ψ U V) (H : E → F) :
    ∫ x in U, H x ∂μ = ∫ y in V, h.jac y • H (h.inv y) ∂μ := by
  have := integral_image_eq_integral_abs_det_fderiv_smul μ h.isOpen_source.measurableSet
    (h.hasFDerivWithinAt_aux subset_rfl) h.injOn (fun y => h.jac y • H (h.inv y))
  rw [h.image_eq] at this
  rw [this]
  refine setIntegral_congr_fun h.isOpen_source.measurableSet fun x hx => ?_
  rw [h.inv_apply hx, smul_smul, h.abs_det_mul_jac hx, one_smul]

/-- **Integrability in the change of variables.** -/
theorem integrableOn_comp_iff (h : C1DiffeoOn Ψ U V) (H : E → F) :
    IntegrableOn H U μ ↔ IntegrableOn (fun y => h.jac y • H (h.inv y)) V μ := by
  have := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ h.isOpen_source.measurableSet
    (h.hasFDerivWithinAt_aux subset_rfl) h.injOn (fun y => h.jac y • H (h.inv y))
  rw [h.image_eq] at this
  rw [this]
  refine integrableOn_congr_fun (fun x hx => ?_) h.isOpen_source.measurableSet
  rw [h.inv_apply hx, smul_smul, h.abs_det_mul_jac hx, one_smul]

/-- A function which is integrable on a compact subset of `V` has integrable pull-back on the
corresponding compact subset of `U`. -/
theorem integrableOn_comp_compact (h : C1DiffeoOn Ψ U V) {H : E → F} {K : Set E}
    (hKU : K ⊆ U) (hK : IsCompact K) (hH : IntegrableOn H (Ψ '' K) μ) :
    IntegrableOn (fun x => H (Ψ x)) K μ := by
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hK.measurableSet
    (h.hasFDerivWithinAt_aux hKU) (h.injOn.mono hKU) H).1 hH
  have hc : ContinuousOn (fun x => |(fderiv ℝ Ψ x).det|⁻¹) K :=
    ContinuousOn.inv₀ (continuous_abs.comp_continuousOn (h.continuousOn_det.mono hKU))
      fun x hx => abs_ne_zero.2 (h.det_ne_zero x (hKU hx))
  have h2 := h1.continuousOn_smul hc hK
  refine h2.congr_fun (fun x hx => ?_) hK.measurableSet
  have := h.det_ne_zero x (hKU hx)
  simp only [smul_smul]
  rw [inv_mul_cancel₀ (abs_ne_zero.2 this), one_smul]

/-- **Local integrability pulls back.** -/
theorem locallyIntegrableOn_comp (h : C1DiffeoOn Ψ U V) {H : E → F}
    (hH : LocallyIntegrableOn H V μ) : LocallyIntegrableOn (fun x => H (Ψ x)) U μ := by
  rw [locallyIntegrableOn_iff h.isOpen_source.isLocallyClosed]
  intro K hKU hK
  refine h.integrableOn_comp_compact hKU hK ?_
  exact hH.integrableOn_compact_subset
    ((image_mono hKU).trans h.image_eq.subset) (hK.image_of_continuousOn
      (h.continuousOn.mono hKU))

/-- The preimage under `Ψ` of a measurable set, intersected with `U`, is measurable. -/
theorem measurableSet_inter_preimage (h : C1DiffeoOn Ψ U V) {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet (U ∩ Ψ ⁻¹' A) := by
  have hc : Continuous (U.domRestrict Ψ) := h.continuousOn.domRestrict
  have : MeasurableSet ((U.domRestrict Ψ) ⁻¹' A) := hc.measurable hA
  have h2 := h.isOpen_source.measurableSet.subtype_image this
  convert h2 using 1
  ext x
  refine ⟨fun ⟨hx, hy⟩ => ⟨⟨x, hx⟩, hy, rfl⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, hy, rfl⟩
  exact ⟨ha, hy⟩

/-- The preimage under `Ψ` of a null set is null. -/
theorem measure_preimage_eq_zero (h : C1DiffeoOn Ψ U V) {N : Set E} (hN : μ N = 0) :
    μ (U ∩ Ψ ⁻¹' N) = 0 := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (inter_subset_inter_right _ (preimage_mono hNN')) ?_
  have hmeas := h.measurableSet_inter_preimage hN'm
  set S := U ∩ Ψ ⁻¹' N'
  have hSU : S ⊆ U := inter_subset_left
  have himg : Ψ '' S = N' ∩ V := by
    rw [← h.image_eq, inter_comm]
    exact image_inter_preimage Ψ U N'
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image μ hmeas
    (h.hasFDerivWithinAt_aux hSU) (h.injOn.mono hSU)
  rw [himg, measure_mono_null inter_subset_left hN'0] at h1
  have hae := (lintegral_eq_zero_iff'
    (aemeasurable_ofReal_abs_det_fderivWithin μ hmeas (h.hasFDerivWithinAt_aux hSU))).1 h1
  rw [Filter.EventuallyEq, ae_restrict_iff' hmeas] at hae
  refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun x hx hxS => ?_)
  have := hx hxS
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  exact absurd (abs_nonneg _ |>.antisymm this).symm (abs_ne_zero.2 (h.det_ne_zero x (hSU hxS)))

/-- **Almost-everywhere statements pull back.** -/
theorem ae_comp (h : C1DiffeoOn Ψ U V) {P : E → Prop} (hP : ∀ᵐ y ∂μ, y ∈ V → P y) :
    ∀ᵐ x ∂μ, x ∈ U → P (Ψ x) := by
  have h0 : μ {y | ¬ (y ∈ V → P y)} = 0 := ae_iff.1 hP
  have := h.measure_preimage_eq_zero h0
  refine measure_eq_zero_iff_ae_notMem.1 this |>.mono fun x hx hxU => ?_
  by_contra hPx
  exact hx ⟨hxU, fun hVx => hPx (hVx (h.mapsTo hxU))⟩

end ChangeOfVariables

end C1DiffeoOn

end

end AnalysisBase.Sobolev.OpenWeak
