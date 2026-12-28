/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.StructureFields
import AnalysisBase.BoundedVariation.StructureFunctional
import AnalysisBase.FunctionalAnalysis.LocalVectorRiesz

/-!
# The structure measure of a `BV_loc` function

Evans–Gariepy, revised edition, Theorem 5.1, proof, printed p. 195. The Riesz theorem
(`riesz_representation_radon_locallyCompact`) on the locally compact space `↥U`, applied to the
extension of `φ ↦ -∫_U f div φ` to `C_c(↥U, ℝⁿ)`, gives a Radon measure on `↥U` and a polar
density. Its push-forward by the inclusion `↥U → ℝⁿ`, with `σ` extended by zero, is the pair of
Theorem 5.1.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff CompactlySupported

namespace AnalysisBase.BoundedVariation

section Measure

variable {d : ℕ} {U : Set (E d)}

/-- The extension by zero of a function on `↥U`. -/
noncomputable def extVal (σ : ↥U → E d) : E d → E d := Function.extend Subtype.val σ 0

theorem extVal_of_mem (σ : ↥U → E d) {x : E d} (hx : x ∈ U) : extVal σ x = σ ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply σ 0 ⟨x, hx⟩

theorem extVal_comp (σ : ↥U → E d) : extVal σ ∘ Subtype.val = σ := by
  funext a; exact extVal_of_mem σ a.2

theorem isCompact_preimage_val {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact (Subtype.val ⁻¹' K : Set ↥U) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 hKU]
  exact hK

/-- The pairing of a `C¹` field supported in `V` over `U` and over `V`. -/
theorem integral_div_U_eq_V {f : E d → ℝ} {V : Set (E d)} (hVU : V ⊆ U) {φ : E d → E d}
    (hφs : tsupport φ ⊆ V) :
    ∫ x in U, f x * div φ x = ∫ x in V, f x * div φ x := by
  have hoff : ∀ x, x ∉ V → f x * div φ x = 0 := fun x hx => by
    rw [div_eq_zero_of_notMem_tsupport_field (fun h => hx (hφs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => hoff x
    (fun h => hx (hVU h))), setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) hoff]

/-- **The measure of an open set is the variation** (Evans–Gariepy, Theorem 5.1, Remark (iii)
and Definition 1.30): the Riesz measure `μ_U` of the extension `L` satisfies
`μ_U (V) = variation V f` for open `V ⊆ U`. -/
theorem measure_preimage_eq_variation (hU : IsOpen U) {f : E d → ℝ}
    (hfloc : LocallyIntegrableOn f U volume) (L : C_c(↥U, E d) →ₗ[ℝ] ℝ)
    (hLΛ : ∀ g : fieldSub U, L g = Lam hfloc g)
    (hLloc : ∀ K : Set ↥U, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C_c(↥U, E d)) (M : ℝ), 0 ≤ M →
      (∀ x, ‖g x‖ ≤ M) → tsupport (g : ↥U → E d) ⊆ K → |L g| ≤ C * M)
    (μU : Measure ↥U)
    (hV : ∀ V' : Set ↥U, IsOpen V' → μU V' = ⨆ g : {g : C_c(↥U, E d) // (∀ x, ‖g x‖ ≤ 1) ∧
        tsupport (g : ↥U → E d) ⊆ V'}, ENNReal.ofReal (L g))
    {V : Set (E d)} (hVo : IsOpen V) (hVU : V ⊆ U) :
    μU (Subtype.val ⁻¹' V) = variation V f := by
  classical
  haveI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  have hVo' : IsOpen (Subtype.val ⁻¹' V : Set ↥U) := hVo.preimage continuous_subtype_val
  rw [hV _ hVo']
  apply le_antisymm
  · refine iSup_le (fun g => ?_)
    by_cases hvt : variation V f = ⊤
    · rw [hvt]; exact le_top
    set Vt := (variation V f).toReal with hVt
    have hVt0 : 0 ≤ Vt := ENNReal.toReal_nonneg
    obtain ⟨K, hK, hgK, hKV⟩ :=
      exists_compact_between g.1.hasCompactSupport.isCompact hVo' g.2.2
    obtain ⟨C, hC0, hC⟩ := hLloc K hK
    have key : ∀ ε > 0, L g.1 ≤ (1 + ε) * Vt + C * ε := by
      intro ε hε
      obtain ⟨g', hg'K, hg'e⟩ := fieldSub_dense hU g.1 K hK hgK hε
      set ψ := extZero (g' : C_c(↥U, E d)) with hψ
      have hψd : ContDiff ℝ 1 ψ := g'.2
      have hψk : HasCompactSupport ψ := hasCompactSupport_extZero _
      have hψs : tsupport ψ ⊆ V :=
        ((g' : C_c(↥U, E d)).hasCompactSupport.tsupport_extend_zero_subset
          continuous_subtype_val).trans ((image_mono hg'K).trans (by
            rintro _ ⟨a, ha, rfl⟩; exact hKV ha))
      have hb1 : ∀ a, ‖(g' : C_c(↥U, E d)) a‖ ≤ 1 + ε := fun a => by
        have h1 := hg'e a
        have h2 := g.2.1 a
        have := norm_le_norm_add_norm_sub' ((g' : C_c(↥U, E d)) a) (g.1 a)
        linarith
      have hψb : ∀ x, ‖ψ x‖ ≤ 1 + ε := fun x =>
        norm_extZero_le _ (by positivity) hb1 x
      let χ : UnitField d V :=
        { val := (-(1 / (1 + ε))) • ψ
          regular := hψd.const_smul (-(1 / (1 + ε)))
          compact := hψk.smul_left
          inside := (tsupport_smul_subset_right (fun _ => -(1 / (1 + ε))) ψ).trans hψs
          bound := fun x => by
            rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by positivity)]
            calc 1 / (1 + ε) * ‖ψ x‖ ≤ 1 / (1 + ε) * (1 + ε) :=
                  mul_le_mul_of_nonneg_left (hψb x) (by positivity)
              _ = 1 := by field_simp }
      have h1 : ENNReal.ofReal (∫ x in V, f x * div χ.val x) ≤ variation V f :=
        le_iSup (fun ψ : UnitField d V => ENNReal.ofReal (∫ x in V, f x * div ψ.val x)) χ
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hvt).1 h1
      have hLg' : L (g' : C_c(↥U, E d)) = -∫ x in V, f x * div ψ x := by
        have := hLΛ g'
        rw [lam_apply] at this
        rw [this, integral_div_U_eq_V hVU hψs]
      have h3 : ∫ x in V, f x * div χ.val x = (1 / (1 + ε)) * L (g' : C_c(↥U, E d)) := by
        show ∫ x in V, f x * div ((-(1 / (1 + ε))) • ψ) x = _
        rw [div_smul' hψd, hLg', ← integral_neg, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h3] at h2
      have h4 : L (g' : C_c(↥U, E d)) ≤ (1 + ε) * Vt := by
        have := (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + ε))
        have e : (1 + ε) * (1 / (1 + ε) * L (g' : C_c(↥U, E d))) = L (g' : C_c(↥U, E d)) := by
          field_simp
        linarith
      have h5 : |L (g.1 - (g' : C_c(↥U, E d)))| ≤ C * ε := by
        refine hC _ ε hε.le (fun x => ?_) ?_
        · simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
          rw [norm_sub_rev]; exact hg'e x
        · exact (FunctionalAnalysis.tsupport_cc_sub _ _).trans
            ((union_subset_union (hgK.trans interior_subset) hg'K).trans (by rw [union_self]))
      rw [map_sub] at h5
      have := (abs_le.1 h5).2
      linarith
    have hLg : L g.1 ≤ Vt := by
      refine le_of_forall_pos_le_add (fun δ hδ => ?_)
      have hpos : 0 < Vt + C + 1 := by positivity
      have := key (δ / (Vt + C + 1)) (by positivity)
      have ht : δ / (Vt + C + 1) * (Vt + C + 1) = δ := div_mul_cancel₀ _ hpos.ne'
      have ht0 : 0 ≤ δ / (Vt + C + 1) := by positivity
      nlinarith
    calc ENNReal.ofReal (L g.1) ≤ ENNReal.ofReal Vt := ENNReal.ofReal_le_ofReal hLg
      _ = variation V f := ENNReal.ofReal_toReal hvt
  · refine iSup_le (fun φ => ?_)
    set ψ : E d → E d := (-1 : ℝ) • φ.val with hψ
    have hψd : ContDiff ℝ 1 ψ := φ.regular.const_smul (-1 : ℝ)
    have hψk : HasCompactSupport ψ := φ.compact.smul_left
    have hψs : tsupport ψ ⊆ V :=
      (tsupport_smul_subset_right (fun _ => (-1 : ℝ)) φ.val).trans φ.inside
    have hψU : tsupport ψ ⊆ U := hψs.trans hVU
    set g' : C_c(↥U, E d) := restrictCc ψ hψd.continuous hψk hψU with hg'
    have hge : extZero g' = ψ := extZero_restrictCc _ _ _ _
    have hmem : g' ∈ fieldSub U := by
      show ContDiff ℝ 1 (extZero g')
      rw [hge]; exact hψd
    have hLg' : L g' = ∫ x in V, f x * div φ.val x := by
      have := hLΛ ⟨g', hmem⟩
      rw [lam_apply] at this
      simp only [hge] at this
      rw [this, integral_div_U_eq_V hVU hψs, hψ, div_smul' φ.regular, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hb : ∀ a, ‖g' a‖ ≤ 1 := fun a => by
      show ‖ψ a.1‖ ≤ 1
      rw [hψ, Pi.smul_apply, norm_smul]
      simpa using φ.bound a.1
    have hts : tsupport (g' : ↥U → E d) ⊆ Subtype.val ⁻¹' V :=
      tsupport_comp_val_subset.trans (preimage_mono hψs)
    calc ENNReal.ofReal (∫ x in V, f x * div φ.val x) = ENNReal.ofReal (L g') := by rw [hLg']
      _ ≤ _ := le_iSup (fun g : {g : C_c(↥U, E d) // (∀ x, ‖g x‖ ≤ 1) ∧
          tsupport (g : ↥U → E d) ⊆ Subtype.val ⁻¹' V} => ENNReal.ofReal (L g)) ⟨g', hb, hts⟩

theorem exists_structure (hU : IsOpen U) {f : E d → ℝ}
    (hfloc : LocallyIntegrableOn f U volume)
    (hvar : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      variation V f < ⊤) :
    ∃ (μ : Measure (E d)) (σ : E d → E d),
      μ Uᶜ = 0 ∧ (∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) ∧
      AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun x => inner ℝ (φ x) (σ x)) μ ∧
          (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ) ∧
      ∀ V : Set (E d), IsOpen V → V ⊆ U → μ V = variation V f := by
  classical
  haveI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  obtain ⟨L, hLΛ, hLloc⟩ := exists_lam_extension hU hfloc hvar
  have hLb : ∀ K : Set ↥U, IsCompact K → ∃ C : ℝ, ∀ g : C_c(↥U, E d),
      (∀ x, ‖g x‖ ≤ 1) → tsupport (g : ↥U → E d) ⊆ K → L g ≤ C := fun K hK => by
    obtain ⟨C, -, hC⟩ := hLloc K hK
    exact ⟨C * 1, fun g hg hgK => (le_abs_self _).trans (hC g 1 zero_le_one hg hgK)⟩
  obtain ⟨μU, σU, hreg, hσm, hσ1, hrep, hV⟩ :=
    FunctionalAnalysis.riesz_representation_radon_locallyCompact L hLb
  obtain ⟨σ', hσ'm, hσσ'⟩ := hσm
  have hσ1' : ∀ᵐ a ∂μU, ‖σ' a‖ = 1 := by
    filter_upwards [hσσ', hσ1] with a h1 h2; rw [← h1]; exact h2
  have hrep' : ∀ g : C_c(↥U, E d), Integrable (fun a => inner ℝ (g a) (σ' a)) μU ∧
      L g = ∫ a, inner ℝ (g a) (σ' a) ∂μU := fun g => by
    obtain ⟨h1, h2⟩ := hrep g
    have hae : (fun a => inner ℝ (g a) (σU a)) =ᵐ[μU] fun a => inner ℝ (g a) (σ' a) := by
      filter_upwards [hσσ'] with a ha; rw [ha]
    exact ⟨h1.congr hae, h2.trans (integral_congr_ae hae)⟩
  have hemb : MeasurableEmbedding (Subtype.val : ↥U → E d) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  set μ : Measure (E d) := Measure.map Subtype.val μU with hμ
  set σ : E d → E d := extVal σ' with hσdef
  refine ⟨μ, σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ, hemb.map_apply]
    have : (Subtype.val ⁻¹' Uᶜ : Set ↥U) = ∅ := by ext a; simp [a.2]
    rw [this, measure_empty]
  · intro K hK hKU
    haveI := hreg
    rw [hμ, hemb.map_apply]
    exact (isCompact_preimage_val hK hKU).measure_lt_top
  · refine hemb.aestronglyMeasurable_map_iff.2 ?_
    rw [hσdef, extVal_comp]
    exact hσ'm.aestronglyMeasurable
  · refine hemb.ae_map_iff.2 ?_
    filter_upwards [hσ1'] with a ha
    rw [hσdef, extVal_of_mem σ' a.2]
    exact ha
  · intro φ hφ hk hs
    set g : C_c(↥U, E d) := restrictCc φ hφ.continuous hk hs with hg
    have hge : extZero g = φ := extZero_restrictCc φ hφ.continuous hk hs
    have hgmem : g ∈ fieldSub U := by
      show ContDiff ℝ 1 (extZero g)
      rw [hge]; exact hφ
    have hσval : ∀ a : ↥U, σ a.1 = σ' a := fun a => by
      rw [hσdef, extVal_of_mem σ' a.2]
    have hcomp : (fun x => inner ℝ (φ x) (σ x)) ∘ Subtype.val =
        fun a : ↥U => inner ℝ (g a) (σ' a) := by
      funext a; simp only [Function.comp, hσval, hg, restrictCc_apply]
    refine ⟨?_, ?_⟩
    · refine hemb.integrable_map_iff.2 ?_
      rw [hcomp]; exact (hrep' g).1
    · have h1 : ∫ x, inner ℝ (φ x) (σ x) ∂μ = ∫ a, inner ℝ (g a) (σ' a) ∂μU := by
        rw [hμ, hemb.integral_map]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        simp only [hσval, hg, restrictCc_apply]
      have h2 := hLΛ ⟨g, hgmem⟩
      rw [lam_apply] at h2
      simp only [hge] at h2
      rw [h1, ← (hrep' g).2, h2]
      ring
  · intro V hVo hVU
    rw [hμ, hemb.map_apply]
    exact measure_preimage_eq_variation hU hfloc L hLΛ hLloc μU hV hVo hVU

end Measure

end AnalysisBase.BoundedVariation
