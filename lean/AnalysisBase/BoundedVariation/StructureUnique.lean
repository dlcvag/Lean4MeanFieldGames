/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.StructureFields
import AnalysisBase.BoundedVariation.StructureFunctional
import AnalysisBase.BoundedVariation.StructureMeasure
import AnalysisBase.FunctionalAnalysis.LocalVectorRiesz

/-!
# Uniqueness in the structure theorem

Evans–Gariepy, revised edition, Theorem 5.1, printed pp. 195–196 (the notation `‖Df‖` for the
measure presupposes uniqueness, which the book does not state).

Two pairs `(μ, σ)` that represent `φ ↦ ∫_U f div φ` on the `C¹` fields represent the same
functional on all of `C_c(↥U, ℝⁿ)`, by the density of the `C¹` fields, so they are equal by the
uniqueness in the Riesz representation theorem on `↥U`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff CompactlySupported

namespace AnalysisBase.BoundedVariation

section Unique

variable {d : ℕ} {U : Set (E d)}

/-- The integral of a field of `C_c(↥U, ℝⁿ)` against the pull-back measure is the integral of
its extension by zero against the measure. -/
theorem integral_inner_comap (hU : IsOpen U) {μ : Measure (E d)} (hμ : μ Uᶜ = 0)
    (σ : E d → E d) (g : C_c(↥U, E d)) :
    ∫ a, inner ℝ (g a) (σ a.1) ∂(Measure.comap Subtype.val μ) =
      ∫ x, inner ℝ (extZero g x) (σ x) ∂μ := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥U → E d) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  have hmap : Measure.map (Subtype.val : ↥U → E d)
      (Measure.comap (Subtype.val : ↥U → E d) μ) = μ := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
      simpa using hx)
  conv_rhs => rw [← hmap]
  rw [hemb.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [extZero_of_mem g a.2]

/-- A field bounded by `ε` and supported in a compact set `K` has `|∫ h · σ dμ| ≤ ε μ K`. -/
theorem abs_integral_inner_le_of_support {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {σ : X → E d} (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ ≤ 1)
    {h : C_c(X, E d)} {ε : ℝ} {K : Set X} (hK : IsCompact K) (hε : 0 ≤ ε)
    (hh : ∀ x, ‖h x‖ ≤ ε) (hs : tsupport (h : X → E d) ⊆ K) :
    |∫ x, inner ℝ (h x) (σ x) ∂μ| ≤ ε * μ.real K := by
  have hG : Integrable (K.indicator fun _ => ε) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have hb : ∀ᵐ x ∂μ, ‖inner ℝ (h x) (σ x)‖ ≤ K.indicator (fun _ => ε) x := by
    filter_upwards [hσ] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      calc ‖inner ℝ (h x) (σ x)‖ ≤ ‖h x‖ * ‖σ x‖ := norm_inner_le_norm _ _
        _ ≤ ε * 1 := mul_le_mul (hh x) hx (norm_nonneg _) hε
        _ = ε := mul_one _
    · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport (fun h' => hxK (hs h'))]
      simp
  have := norm_integral_le_of_norm_le hG hb
  rw [integral_indicator_const _ hK.measurableSet] at this
  simpa [mul_comm] using this

theorem map_comap_val (hU : IsOpen U) {μ : Measure (E d)} (hμ : μ Uᶜ = 0) :
    Measure.map (Subtype.val : ↥U → E d) (Measure.comap (Subtype.val : ↥U → E d) μ) = μ := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥U → E d) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  rw [hemb.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
    simpa using hx)

theorem isFiniteMeasureOnCompacts_comap (hU : IsOpen U) {μ : Measure (E d)}
    (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) :
    IsFiniteMeasureOnCompacts (Measure.comap (Subtype.val : ↥U → E d) μ) :=
  ⟨fun K hK => by
    rw [(MeasurableEmbedding.subtype_coe hU.measurableSet).comap_apply]
    exact hμK _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ _)⟩

/-- **Uniqueness core.** Two pairs `(μ, σ)` representing the same pairing on the `C¹` fields
with compact support in `U` are equal. -/
theorem structure_unique_core (hU : IsOpen U) {f : E d → ℝ}
    {μ μ' : Measure (E d)} {σ σ' : E d → E d}
    (hμ : μ Uᶜ = 0) (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hμ' : μ' Uᶜ = 0) (hμK' : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ' K < ⊤)
    (hσm' : AEStronglyMeasurable σ' μ') (hσ' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hrep' : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' := by
  classical
  haveI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  have hemb : MeasurableEmbedding (Subtype.val : ↥U → E d) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  set μU : Measure ↥U := Measure.comap (Subtype.val : ↥U → E d) μ with hμU
  set μU' : Measure ↥U := Measure.comap (Subtype.val : ↥U → E d) μ' with hμU'
  haveI : IsFiniteMeasureOnCompacts μU := isFiniteMeasureOnCompacts_comap hU hμK
  haveI : IsFiniteMeasureOnCompacts μU' := isFiniteMeasureOnCompacts_comap hU hμK'
  have hmap : Measure.map (Subtype.val : ↥U → E d) μU = μ := map_comap_val hU hμ
  have hmap' : Measure.map (Subtype.val : ↥U → E d) μU' = μ' := map_comap_val hU hμ'
  have hσmU : AEStronglyMeasurable (fun a : ↥U => σ a.1) μU := by
    have := hemb.aestronglyMeasurable_map_iff (g := σ) (μ := μU)
    rw [hmap] at this
    exact this.1 hσm
  have hσmU' : AEStronglyMeasurable (fun a : ↥U => σ' a.1) μU' := by
    have := hemb.aestronglyMeasurable_map_iff (g := σ') (μ := μU')
    rw [hmap'] at this
    exact this.1 hσm'
  have hσ1U : ∀ᵐ a ∂μU, ‖σ a.1‖ = 1 := by
    have := hemb.ae_map_iff (μ := μU) (p := fun x => ‖σ x‖ = 1)
    rw [hmap] at this
    exact this.1 hσ
  have hσ1U' : ∀ᵐ a ∂μU', ‖σ' a.1‖ = 1 := by
    have := hemb.ae_map_iff (μ := μU') (p := fun x => ‖σ' x‖ = 1)
    rw [hmap'] at this
    exact this.1 hσ'
  haveI : μU.Regular := inferInstance
  haveI : μU'.Regular := inferInstance
  have hB : ∀ᵐ a ∂μU, ‖σ a.1‖ ≤ 1 := by filter_upwards [hσ1U] with a ha; exact ha.le
  have hB' : ∀ᵐ a ∂μU', ‖σ' a.1‖ ≤ 1 := by filter_upwards [hσ1U'] with a ha; exact ha.le
  have hgi : ∀ {ν : Measure ↥U} [IsFiniteMeasureOnCompacts ν] (g : C_c(↥U, E d)),
      Integrable g ν := fun g => g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hI : ∀ g : C_c(↥U, E d), Integrable (fun a => inner ℝ (g a) (σ a.1)) μU := fun g =>
    FunctionalAnalysis.inner_integrable (σ := fun a : ↥U => σ a.1) hσmU hB (hgi g)
  have hI' : ∀ g : C_c(↥U, E d), Integrable (fun a => inner ℝ (g a) (σ' a.1)) μU' := fun g =>
    FunctionalAnalysis.inner_integrable (σ := fun a : ↥U => σ' a.1) hσmU' hB' (hgi g)
  let L : C_c(↥U, E d) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ a, inner ℝ (g a) (σ a.1) ∂μU
      map_add' := fun g h => by
        simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, inner_add_left]
        exact integral_add (hI g) (hI h)
      map_smul' := fun c g => by
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, inner_smul_left,
          RingHom.id_apply, smul_eq_mul, conj_trivial]
        exact integral_const_mul c _ }
  have hLdef : ∀ g, L g = ∫ a, inner ℝ (g a) (σ a.1) ∂μU := fun _ => rfl
  have hfield : ∀ g : C_c(↥U, E d), ContDiff ℝ 1 (extZero g) →
      ∫ a, inner ℝ (g a) (σ a.1) ∂μU = ∫ a, inner ℝ (g a) (σ' a.1) ∂μU' := by
    intro g hg
    rw [integral_inner_comap hU hμ, integral_inner_comap hU hμ']
    have h1 := hrep (extZero g) hg (hasCompactSupport_extZero g) (tsupport_extZero_subset g)
    have h2 := hrep' (extZero g) hg (hasCompactSupport_extZero g) (tsupport_extZero_subset g)
    linarith
  have hL' : ∀ g : C_c(↥U, E d), L g = ∫ a, inner ℝ (g a) (σ' a.1) ∂μU' := by
    intro g
    obtain ⟨K, hK, hgK⟩ := exists_compact_superset g.hasCompactSupport.isCompact
    have key : ∀ ε > 0, |L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU'| ≤
        ε * (μU.real K + μU'.real K) := by
      intro ε hε
      obtain ⟨g', hg'K, hg'e⟩ := fieldSub_dense hU g K hK hgK hε
      have h0 := hfield (g' : C_c(↥U, E d)) g'.2
      have hsK : tsupport (⇑(g - (g' : C_c(↥U, E d)))) ⊆ K :=
        (FunctionalAnalysis.tsupport_cc_sub _ _).trans
          ((union_subset_union (hgK.trans interior_subset) hg'K).trans (by rw [union_self]))
      have hbd : ∀ x, ‖(g - (g' : C_c(↥U, E d))) x‖ ≤ ε := fun x => by
        simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
        rw [norm_sub_rev]; exact hg'e x
      have e1 : L g - ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ a.1) ∂μU =
          ∫ a, inner ℝ ((g - (g' : C_c(↥U, E d))) a) (σ a.1) ∂μU := by
        rw [hLdef g, ← integral_sub (hI g) (hI _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        simp [inner_sub_left]
      have e2 : (∫ a, inner ℝ (g a) (σ' a.1) ∂μU') -
          ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ' a.1) ∂μU' =
          ∫ a, inner ℝ ((g - (g' : C_c(↥U, E d))) a) (σ' a.1) ∂μU' := by
        rw [← integral_sub (hI' g) (hI' _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        simp [inner_sub_left]
      have b1 := abs_integral_inner_le_of_support hσmU hB hK hε.le hbd hsK
      have b2 := abs_integral_inner_le_of_support hσmU' hB' hK hε.le hbd hsK
      rw [← e1] at b1
      rw [← e2] at b2
      have hrw : L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU' =
          (L g - ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ a.1) ∂μU) -
          ((∫ a, inner ℝ (g a) (σ' a.1) ∂μU') -
            ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ' a.1) ∂μU') := by
        rw [← h0]; ring
      rw [hrw]
      calc _ ≤ |L g - ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ a.1) ∂μU| +
            |(∫ a, inner ℝ (g a) (σ' a.1) ∂μU') -
              ∫ a, inner ℝ ((g' : C_c(↥U, E d)) a) (σ' a.1) ∂μU'| := abs_sub _ _
        _ ≤ ε * μU.real K + ε * μU'.real K := add_le_add b1 b2
        _ = ε * (μU.real K + μU'.real K) := by ring
    have hc : 0 ≤ μU.real K + μU'.real K := by positivity
    by_contra hne
    have hpos : 0 < |L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU'| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU'| / (2 * (μU.real K + μU'.real K + 1)))
      (by positivity)
    have hq : 0 < μU.real K + μU'.real K + 1 := by positivity
    have e : |L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU'| / (2 * (μU.real K + μU'.real K + 1)) *
        (μU.real K + μU'.real K) ≤ |L g - ∫ a, inner ℝ (g a) (σ' a.1) ∂μU'| / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨hμeq, hσeq⟩ := FunctionalAnalysis.riesz_unique_general L hσmU hσ1U hLdef hσmU' hσ1U' hL'
  have hμμ' : μ = μ' := by rw [← hmap, ← hmap', hμeq]
  refine ⟨hμμ', ?_⟩
  have := hemb.ae_map_iff (μ := μU) (p := fun x => σ x = σ' x)
  rw [hmap] at this
  exact this.2 hσeq

end Unique

end AnalysisBase.BoundedVariation
