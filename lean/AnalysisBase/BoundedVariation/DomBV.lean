/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CollarGaussGreen
import AnalysisBase.BoundedVariation.BoxBVDefs

/-!
# Anisotropic bounded variation on the cylinder over a `C²` domain: the definition

The domain version of `HasBoxBV`. `E` is a nontrivial finite-dimensional real inner product space
with an additive Haar measure `μ`, `Ω ⊆ E` is a bounded open set (a `C²` domain: the theorems carry
a collar `C2Collar Ω δ U` where they need one), `0 < T`, and the space-time cylinder is
`Q = (0, T) × Ω ⊆ ℝ × E` (time first) with the measure `Leb ⊗ μ` restricted to it. The lateral
measure is `dt ⊗ σ`, with `σ = collarSurfaceMeasure Ω μ` the collar surface measure on `∂Ω`.

`HasDomBV Ω μ T u g τ u0 uEnd uLat` says that `u ∈ L¹(Q)` has

* the spatial gradient `g`, an `L¹` function `Q → (E →L[ℝ] ℝ)` (the same form as the weak
  derivative of `Sobolev/OpenWeak.lean`; `g z v` is the derivative in the direction `v`),
* the time derivative `τ`, a finite signed measure carried by the open cylinder,
* the traces `u0`, `uEnd ∈ L¹(Ω, μ)` at `t = 0` and `t = T`,
* the lateral trace `uLat ∈ L¹(dt ⊗ σ)`,

tied to `u` by the two Green identities against every `C¹` function `φ` of `ℝ × E` (no vanishing
required):

* `∫∫_Q u ∂ₜφ = -∫ φ dτ + ∫_Ω uEnd φ(T, ·) - ∫_Ω u0 φ(0, ·)`,
* `∫∫_Q (u ∂ᵥφ + (g · v) φ) = ∫ uLat φ ⟪ν, v⟫ d(dt ⊗ σ)` for every direction `v`,

where `ν = outerNormal Ω = -∇d` is the outer unit normal. This is the library form of the draft
`IsAnisoBV` of `docs/drafts/GomesRicciardi2026/MainTheoremsSmooth.lean`. The differences from
`HasBoxBV`: the gradient is a function with values in `E →L[ℝ] ℝ` and the identity in space is
for every direction `v ∈ E` (for the box, the coordinate directions `eᵢ`); the lateral term is the
single integral with the normal in place of the difference of the two face integrals.

* `HasDomBV`: the definition.
* `HasDomBV.integrable_test`, `HasDomBV.integrable_u_mul_fderiv`, `HasDomBV.integrable_lateral`:
  the terms of the two identities are integrable (the identities are not vacuous).
* `HasDomBV.time_weak`, `HasDomBV.space_weak`: the interior forms of the two identities.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The open space-time cylinder `Q = (0, T) × Ω`, time first. -/
def domCylinder (Ω : Set E) (T : ℝ) : Set (ℝ × E) := Ioo 0 T ×ˢ Ω

/-- Lebesgue measure `dt ⊗ μ` on the open cylinder. -/
abbrev domCylinderMeasure (Ω : Set E) (μ : Measure E) (T : ℝ) : Measure (ℝ × E) :=
  (volume.prod μ).restrict (domCylinder Ω T)

/-- The lateral measure `dt ⊗ σ` on `(0, T) × ∂Ω`, with `σ` the collar surface measure. -/
def domLateralMeasure (Ω : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] (T : ℝ) :
    Measure (ℝ × E) :=
  (volume.restrict (Ioo 0 T)).prod (collarSurfaceMeasure Ω μ)

/-- **Anisotropic bounded variation on the cylinder over a domain** (library form of the draft
`IsAnisoBV`). `g` is the spatial gradient (`g z v` the derivative in the direction `v`), `τ` the
time derivative (a finite signed measure carried by the open cylinder), `u0` and `uEnd` the traces
at `t = 0` and `t = T`, `uLat` the lateral trace on `(0,T) × ∂Ω`; all are tied to `u` by the two
Green identities against every `C¹` function of `ℝ × E`. -/
structure HasDomBV (Ω : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] (T : ℝ) (u : ℝ × E → ℝ)
    (g : ℝ × E → E →L[ℝ] ℝ) (τ : SignedMeasure (ℝ × E)) (u0 uEnd : E → ℝ)
    (uLat : ℝ × E → ℝ) : Prop where
  /-- `u ∈ L¹(Q)`. -/
  integrable_u : Integrable u (domCylinderMeasure Ω μ T)
  /-- The spatial gradient is in `L¹(Q)`, in each direction. -/
  integrable_g : ∀ v : E, Integrable (fun z => g z v) (domCylinderMeasure Ω μ T)
  /-- The time measure charges nothing outside the open cylinder. -/
  carried : ∀ A : Set (ℝ × E), MeasurableSet A → Disjoint A (domCylinder Ω T) → τ A = 0
  /-- The initial trace is in `L¹(Ω)`. -/
  integrable_u0 : Integrable u0 (μ.restrict Ω)
  /-- The terminal trace is in `L¹(Ω)`. -/
  integrable_uEnd : Integrable uEnd (μ.restrict Ω)
  /-- The lateral trace is in `L¹(dt ⊗ σ)`. -/
  integrable_uLat : Integrable uLat (domLateralMeasure Ω μ T)
  /-- The Green identity in time. -/
  green_time : ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ →
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T =
      -(∫ᵛ z, φ z ∂•τ) + (∫ x, uEnd x * φ (T, x) ∂μ.restrict Ω)
        - ∫ x, u0 x * φ (0, x) ∂μ.restrict Ω
  /-- The Green identity in space, in every direction `v`. -/
  green_space : ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → ∀ v : E,
    ∫ z, (u z * fderiv ℝ φ z (0, v) + g z v * φ z) ∂domCylinderMeasure Ω μ T =
      ∫ z, uLat z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T

end Defs

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E}

/-- The cylinder over an open set is open. -/
theorem domCylinder_isOpen (hΩ : IsOpen Ω) : IsOpen (domCylinder Ω T) :=
  isOpen_Ioo.prod hΩ

theorem measurableSet_domCylinder (hΩ : IsOpen Ω) : MeasurableSet (domCylinder Ω T) :=
  (domCylinder_isOpen hΩ).measurableSet

/-- The cylinder measure is the product of the time and space measures. -/
theorem domCylinderMeasure_eq_prod :
    domCylinderMeasure Ω μ T = (volume.restrict (Ioo 0 T)).prod (μ.restrict Ω) := by
  rw [domCylinderMeasure, domCylinder, Measure.prod_restrict]

/-- The restriction of `μ` to a bounded set is finite. -/
theorem domBV_isFiniteMeasure_restrict (hbdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (μ.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩

/-- The cylinder over a bounded set has finite measure. -/
theorem domBV_isFiniteMeasure_cylinder (hbdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (domCylinderMeasure Ω μ T) := by
  have := domBV_isFiniteMeasure_restrict (μ := μ) hbdd
  rw [domCylinderMeasure_eq_prod]
  infer_instance

/-- The lateral measure is finite. -/
theorem domBV_isFiniteMeasure_lateral (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (domLateralMeasure Ω μ T) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  unfold domLateralMeasure
  infer_instance

/-- The open cylinder lies in the compact set `[0,T] × closure Ω`. -/
theorem domCylinder_subset_Icc (Ω : Set E) (T : ℝ) :
    domCylinder Ω T ⊆ Icc 0 T ×ˢ closure Ω :=
  prod_mono Ioo_subset_Icc_self subset_closure

/-- A continuous function is integrable on the cylinder over a bounded set. -/
theorem domBV_integrable_cylinder_of_continuous (hbdd : Bornology.IsBounded Ω)
    {f : ℝ × E → ℝ} (hf : Continuous f) : Integrable f (domCylinderMeasure Ω μ T) :=
  ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hbdd.isCompact_closure)).mono_set
    (domCylinder_subset_Icc Ω T))

/-- A continuous function is integrable on a bounded set. -/
theorem domBV_integrable_restrict_of_continuous (hbdd : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : Continuous f) : Integrable f (μ.restrict Ω) :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

/-- An integrable function times a continuous function is integrable on the cylinder. -/
theorem domBV_integrable_mul_continuous (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {f ψ : ℝ × E → ℝ} (hf : Integrable f (domCylinderMeasure Ω μ T)) (hψ : Continuous ψ) :
    Integrable (fun z => f z * ψ z) (domCylinderMeasure Ω μ T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hψ.continuousOn
  refine hf.mul_bdd hψ.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_domCylinder h.isOpen_domain)] with z hz
  exact hC z (domCylinder_subset_Icc Ω T hz)

/-- The lateral measure is carried by `[0,T] × ∂Ω`. -/
theorem domLateral_ae_mem (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    ∀ᵐ z ∂domLateralMeasure Ω μ T, z ∈ Icc 0 T ×ˢ frontier Ω := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  unfold domLateralMeasure
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod isClosed_frontier.measurableSet)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T))] with t ht
  filter_upwards [ae_mem_frontier (μ := μ) h hbdd] with x hx
  exact ⟨Ioo_subset_Icc_self ht, hx⟩

/-- The outer normal field is measurable. -/
theorem measurable_outerNormal (Ω : Set E) : Measurable (outerNormal Ω) := by
  unfold outerNormal gradient
  exact ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
    (measurable_fderiv ℝ _)).neg

/-- A bounded-by-a-constant function times the normal component: an integrable function times
`φ ⟪ν, v⟫` is integrable for the lateral measure, for `φ` continuous. -/
theorem domBV_integrable_lateral_mul (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {f φ : ℝ × E → ℝ} (hf : Integrable f (domLateralMeasure Ω μ T)) (hφ : Continuous φ)
    (v : E) :
    Integrable (fun z => f z * φ z * inner ℝ (outerNormal Ω z.2) v)
      (domLateralMeasure Ω μ T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hφ.continuousOn
  have hm : AEStronglyMeasurable (fun z : ℝ × E => φ z * inner ℝ (outerNormal Ω z.2) v)
      (domLateralMeasure Ω μ T) :=
    (hφ.measurable.mul (((measurable_outerNormal Ω).comp measurable_snd).inner
      measurable_const)).aestronglyMeasurable
  have := hf.mul_bdd hm (c := C * ‖v‖) (by
    filter_upwards [domLateral_ae_mem (μ := μ) (T := T) h hbdd] with z hz
    have h1 : ‖φ z‖ ≤ C := hC z ⟨hz.1, frontier_subset_closure hz.2⟩
    have h2 : |inner ℝ (outerNormal Ω z.2) v| ≤ ‖v‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_outerNormal_eq_one h hz.2, one_mul]
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((norm_nonneg _).trans h1))
  simpa only [mul_assoc] using this

end Basic

section Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E}

/-- A continuous function is integrable against the variation of a finite signed measure carried
by the open cylinder. -/
theorem domBV_integrable_variation_of_continuous (hbdd : Bornology.IsBounded Ω)
    {τ : SignedMeasure (ℝ × E)} (hτ : τ.variation (domCylinder Ω T)ᶜ = 0) {φ : ℝ × E → ℝ}
    (hφ : Continuous φ) : Integrable φ τ.variation := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  have : ∀ᵐ z ∂τ.variation, z ∈ domCylinder Ω T := by
    rw [ae_iff]
    exact hτ
  filter_upwards [this] with z hz using hC z (domCylinder_subset_Icc Ω T hz)

namespace HasDomBV

variable {u : ℝ × E → ℝ} {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- The variation of `τ` vanishes outside the open cylinder. -/
theorem variation_compl_eq_zero (hC : C2Collar Ω δ U)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) : τ.variation (domCylinder Ω T)ᶜ = 0 :=
  boxBV_variation_eq_zero_of_forall τ (measurableSet_domCylinder hC.isOpen_domain).compl
    fun A hA hAS => h.carried A hA (disjoint_compl_left.mono_left hAS)

/-- Every continuous function is integrable against `τ`, so the pairing `∫ᵛ φ ∂•τ` in
`green_time` is a genuine integral. -/
theorem integrable_test (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : Continuous φ) :
    τ.Integrable φ :=
  domBV_integrable_variation_of_continuous hbdd (h.variation_compl_eq_zero hC) hφ

/-- The pairing with `τ` is the difference of the integrals against the Jordan parts. -/
theorem integral_test_eq_jordan (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : Continuous φ) :
    ∫ᵛ z, φ z ∂•τ = (∫ z, φ z ∂τ.toJordanDecomposition.posPart) -
      ∫ z, φ z ∂τ.toJordanDecomposition.negPart :=
  integral_signed_eq_jordan τ (h.integrable_test hC hbdd hφ)

/-- `u ∂ᵥφ` is integrable on the cylinder for `φ` of class `C¹`. -/
theorem integrable_u_mul_fderiv (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (w : ℝ × E) : Integrable (fun z => u z * fderiv ℝ φ z w) (domCylinderMeasure Ω μ T) :=
  domBV_integrable_mul_continuous hC hbdd h.integrable_u
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- `(g · v) φ` is integrable on the cylinder for `φ` continuous. -/
theorem integrable_g_mul (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : Continuous φ) (v : E) :
    Integrable (fun z => g z v * φ z) (domCylinderMeasure Ω μ T) :=
  domBV_integrable_mul_continuous hC hbdd (h.integrable_g v) hφ

/-- The lateral term `uLat φ ⟪ν, v⟫` of `green_space` is integrable, so the identity is not
vacuous there. -/
theorem integrable_lateral (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : Continuous φ) (v : E) :
    Integrable (fun z => uLat z * φ z * inner ℝ (outerNormal Ω z.2) v)
      (domLateralMeasure Ω μ T) :=
  domBV_integrable_lateral_mul hC hbdd h.integrable_uLat hφ v

/-- **The time derivative in the interior.** For a `C¹` test vanishing at both time faces,
`∫∫ u ∂ₜφ = -∫ φ dτ`. -/
theorem time_weak (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (h0 : ∀ x, φ (0, x) = 0) (hT : ∀ x, φ (T, x) = 0) :
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T = -(∫ᵛ z, φ z ∂•τ) := by
  have := h.green_time φ hφ
  simp only [h0, hT, mul_zero, integral_zero, add_zero, sub_zero] at this
  exact this

/-- **The spatial gradient in the interior.** For a `C¹` test vanishing on `[·] × ∂Ω`,
`∫∫ u ∂ᵥφ = -∫∫ (g · v) φ`. -/
theorem space_weak (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E)
    (hl : ∀ z : ℝ × E, z.2 ∈ frontier Ω → φ z = 0) :
    ∫ z, u z * fderiv ℝ φ z (0, v) ∂domCylinderMeasure Ω μ T =
      -∫ z, g z v * φ z ∂domCylinderMeasure Ω μ T := by
  have h1 := h.green_space φ hφ v
  have hz : ∫ z, uLat z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
    simp [hl z hz.2]
  rw [hz, integral_add (h.integrable_u_mul_fderiv hC hbdd hφ _)
    (h.integrable_g_mul hC hbdd hφ.continuous v)] at h1
  linarith

end HasDomBV

end Variation

end

end AnalysisBase.BoundedVariation
