/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderLinear

/-!
# Lebesgue decomposition of a signed measure whose positive part has a density

The bounds of Theorem `weak.exists` are stated in this package through Jordan parts
(`FourBounds`: `τ⁻ = n dz`; `FifthBound`: `(-τ + H(Du,0) dz)⁺ = h dz`), while the paper's proof of
`weak.is.strong` uses the Lebesgue decomposition (`u_t^s ≥ 0`, `(u_t^ac)⁻ ∈ L^β'`,
`(-u_t^ac + H(Du,0))⁺ ∈ L^β'`). This file proves the translation, in general.

* `apply_eq_singularPart_add_integral`: `σ A = σ^s A + ∫_A σ^{ac}` for measurable `A`.
* `decomp_of_posPart`: if the positive Jordan part of `σ` is `f dμ` (`f ≥ 0` integrable), then
  `σ^s ≤ 0` and `σ^{ac} ≤ f` a.e.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.GomesUcer2026

noncomputable section

section Decomp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- `σ A = σ^s A + ∫_A σ^{ac} dμ` (the Lebesgue decomposition, evaluated on a measurable set). -/
theorem apply_eq_singularPart_add_integral (σ : SignedMeasure Ω) {A : Set Ω}
    (hA : MeasurableSet A) :
    σ A = σ.singularPart μ A + ∫ z in A, σ.rnDeriv μ z ∂μ := by
  have h := congrArg (fun s : SignedMeasure Ω => s A)
    (σ.singularPart_add_withDensity_rnDeriv_eq (μ := μ))
  simp only [add_apply] at h
  rw [withDensityᵥ_apply (σ.integrable_rnDeriv μ) hA] at h
  exact h.symm

/-- A signed measure is bounded above on measurable sets by its positive part, and the latter
is `∫_A f` when it has the density `f`. -/
theorem apply_le_integral_of_posPart (σ : SignedMeasure Ω) {f : Ω → ℝ}
    (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (h : σ.toJordanDecomposition.posPart = μ.withDensity (fun z => ENNReal.ofReal (f z)))
    {A : Set Ω} (hA : MeasurableSet A) : σ A ≤ ∫ z in A, f z ∂μ := by
  have h1 := congrArg (fun s : SignedMeasure Ω => s A)
    (SignedMeasure.toSignedMeasure_toJordanDecomposition σ)
  simp only [JordanDecomposition.toSignedMeasure,
    Measure.toSignedMeasure_sub_apply hA] at h1
  rw [← h1]
  have hneg : 0 ≤ σ.toJordanDecomposition.negPart.real A := measureReal_nonneg
  have hpos : σ.toJordanDecomposition.posPart.real A = ∫ z in A, f z ∂μ := by
    rw [h, measureReal_def, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hf0) hf.aestronglyMeasurable.restrict]
  linarith

/-- If the positive Jordan part of `σ` is `f dμ` with `f ≥ 0` integrable, then the singular part
of `σ` is `≤ 0` and its density is `≤ f` a.e. (the translation of `FourBounds` and `FifthBound`
into the Lebesgue-decomposition form used in the paper). -/
theorem decomp_of_posPart (σ : SignedMeasure Ω) {f : Ω → ℝ}
    (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (h : σ.toJordanDecomposition.posPart = μ.withDensity (fun z => ENNReal.ofReal (f z))) :
    (∀ A : Set Ω, MeasurableSet A → σ.singularPart μ A ≤ 0) ∧ σ.rnDeriv μ ≤ᵐ[μ] f := by
  obtain ⟨s, hs, hs1, hs2⟩ := SignedMeasure.mutuallySingular_singularPart σ μ
  have hnull : μ sᶜ = 0 := by
    have := hs2 sᶜ subset_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hs.compl] at this
  -- integrals over a set agree with integrals over its intersection with `s`
  have hae : ∀ B : Set Ω, B ∩ s =ᵐ[μ] B := fun B => by
    have := sdiff_null_ae_eq_self (s := B) hnull
    rwa [Set.sdiff_compl] at this
  have hint : ∀ (g : Ω → ℝ) (B : Set Ω), ∫ z in B ∩ s, g z ∂μ = ∫ z in B, g z ∂μ :=
    fun g B => setIntegral_congr_set (hae B)
  -- on `s` the measure `σ` is bounded by `f dμ`, and `σ^s` vanishes there
  have hs_apply : ∀ B : Set Ω, MeasurableSet B →
      σ (B ∩ s) = ∫ z in B ∩ s, σ.rnDeriv μ z ∂μ := fun B hB => by
    rw [apply_eq_singularPart_add_integral (μ := μ) σ (hB.inter hs), hs1 _ inter_subset_right, zero_add]
  refine ⟨fun A hA => ?_, ?_⟩
  · have hdecomp : σ.singularPart μ A = σ.singularPart μ (A ∩ sᶜ) := by
      have hu : A = (A ∩ s) ∪ (A ∩ sᶜ) := by rw [← inter_union_distrib_left, union_compl_self,
        inter_univ]
      have hd : Disjoint (A ∩ s) (A ∩ sᶜ) :=
        (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      conv_lhs => rw [hu]
      rw [VectorMeasure.of_union hd (hA.inter hs) (hA.inter hs.compl),
        hs1 _ inter_subset_right, zero_add]
    rw [hdecomp]
    have h2 := apply_eq_singularPart_add_integral σ (μ := μ) (hA.inter hs.compl)
    have h3 := apply_le_integral_of_posPart σ hf hf0 h (hA.inter hs.compl)
    have hz : μ (A ∩ sᶜ) = 0 := measure_mono_null inter_subset_right hnull
    rw [Measure.restrict_eq_zero.2 hz, integral_zero_measure] at h2 h3
    linarith
  · refine ae_le_of_forall_setIntegral_le (σ.integrable_rnDeriv μ) hf fun B hB _ => ?_
    rw [← hint, ← hint (fun z => f z)]
    have h3 := apply_le_integral_of_posPart σ hf hf0 h (hB.inter hs)
    rw [hs_apply B hB] at h3
    exact h3

/-- The density of `f dμ` is `f`. -/
theorem rnDeriv_withDensityᵥ {f : Ω → ℝ} (hf : Integrable f μ) :
    SignedMeasure.rnDeriv (μ.withDensityᵥ f) μ =ᵐ[μ] f :=
  (SignedMeasure.eq_rnDeriv (μ := μ) (0 : SignedMeasure Ω) f hf
    VectorMeasure.MutuallySingular.zero_left (by rw [zero_add])).symm

/-- `FourBounds`, third clause: if `σ⁻ = n dμ` then `σ^s ≥ 0` and `(σ^{ac})⁻ ≤ n`. -/
theorem decomp_of_negPart (σ : SignedMeasure Ω) {n : Ω → ℝ}
    (hn : Integrable n μ) (hn0 : 0 ≤ᵐ[μ] n)
    (h : σ.toJordanDecomposition.negPart = μ.withDensity (fun z => ENNReal.ofReal (n z))) :
    (∀ A : Set Ω, MeasurableSet A → 0 ≤ σ.singularPart μ A) ∧
      ∀ᵐ z ∂μ, -(σ.rnDeriv μ z) ≤ n z := by
  have hneg : (-σ).toJordanDecomposition.posPart =
      μ.withDensity (fun z => ENNReal.ofReal (n z)) := by
    rw [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart, h]
  obtain ⟨h1, h2⟩ := decomp_of_posPart (-σ) hn hn0 hneg
  refine ⟨fun A hA => ?_, ?_⟩
  · have := h1 A hA
    rwa [SignedMeasure.singularPart_neg, neg_apply, neg_nonpos] at this
  · filter_upwards [h2, SignedMeasure.rnDeriv_neg σ μ] with z hz hz'
    rwa [hz'] at hz

/-- `FifthBound`: if `(-σ + H₀ dμ)⁺ = h dμ` then `σ^s ≥ 0` and
`(-σ^{ac} + H₀) ≤ h` a.e. -/
theorem decomp_of_posPart_add (σ : SignedMeasure Ω) {H₀ h : Ω → ℝ}
    (hH : Integrable H₀ μ) (hh : Integrable h μ) (hh0 : 0 ≤ᵐ[μ] h)
    (hpos : (-σ + μ.withDensityᵥ H₀).toJordanDecomposition.posPart =
      μ.withDensity (fun z => ENNReal.ofReal (h z))) :
    (∀ A : Set Ω, MeasurableSet A → 0 ≤ σ.singularPart μ A) ∧
      ∀ᵐ z ∂μ, -(σ.rnDeriv μ z) + H₀ z ≤ h z := by
  obtain ⟨h1, h2⟩ := decomp_of_posPart (-σ + μ.withDensityᵥ H₀) hh hh0 hpos
  refine ⟨fun A hA => ?_, ?_⟩
  · have := h1 A hA
    rwa [SignedMeasure.singularPart_add, SignedMeasure.singularPart_neg,
      AnalysisBase.BoundedVariation.singularPart_withDensityᵥ μ H₀, add_zero, neg_apply,
      neg_nonpos] at this
  · filter_upwards [h2, SignedMeasure.rnDeriv_add (-σ) (μ.withDensityᵥ H₀) μ,
      SignedMeasure.rnDeriv_neg σ μ, rnDeriv_withDensityᵥ hH] with z hz hz1 hz2 hz3
    rw [hz1, Pi.add_apply, hz2, Pi.neg_apply, hz3] at hz
    exact hz

end Decomp

end

end Papers.GomesUcer2026
