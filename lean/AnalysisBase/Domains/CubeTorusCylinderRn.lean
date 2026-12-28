/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderDecomp

/-!
# Radon–Nikodym derivatives across the section of the cell cylinder

Let `τ` be a signed measure on the torus cylinder `ℝ × 𝕋ᵈ` carried by `(0,T) × 𝕋ᵈ`, and
`signedToCube d τ` its pushforward through the section `cylSecIco` into `ℝ × [0,1)^d`, a signed
measure on the whole space `ℝ × ℝ^d` carried by the cell. Lebesgue measure on `ℝ × ℝ^d` and the
cylinder measure are related by `cylinderMeasure.map cylSecIco = volume.restrict cell`.

* `rnDeriv_restrict_right`: for a finite measure `P` carried by a measurable `C`, the
  Radon–Nikodym derivative against `ν.restrict C` is that against `ν`, almost everywhere on `C`.
* `rnDeriv_map_cylSecIco`, `rnDeriv_signedToCube`: the density of the absolutely continuous
  part of `signedToCube d τ` against `volume`, read through the section, is the density of that
  of `τ` against the cylinder measure.
* `negPart_of_signedToCube`: the converse of `negPart_signedToCube`: a density of the negative
  part of `signedToCube d τ` against `volume` gives one of the negative part of `τ`.
* `singularPartNonneg_signedToCube_iff`: the singular part of `signedToCube d τ` against
  `volume` is nonnegative if and only if that of `τ` against the cylinder measure is.
-/

open MeasureTheory Set AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.Domains

noncomputable section

section Restrict

variable {Y : Type*} [MeasurableSpace Y]

/-- For a finite measure `P` carried by a measurable set `C`, the Radon–Nikodym derivative of `P`
against `ν.restrict C` is that against `ν`, almost everywhere on `C`. -/
theorem rnDeriv_restrict_right (P ν : Measure Y) [IsFiniteMeasure P] [SigmaFinite ν]
    {C : Set Y} (hC : MeasurableSet C) (hP : P Cᶜ = 0) :
    P.rnDeriv (ν.restrict C) =ᵐ[ν.restrict C] P.rnDeriv ν := by
  have hPC : P.restrict C = P := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hP)
  have hdec := P.haveLebesgueDecomposition_add ν
  have hadd : P = (P.singularPart ν).restrict C +
      (ν.restrict C).withDensity (P.rnDeriv ν) := by
    conv_lhs => rw [← hPC, hdec]
    rw [Measure.restrict_add, restrict_withDensity hC]
  have hs : (P.singularPart ν).restrict C ⟂ₘ ν.restrict C :=
    ((Measure.mutuallySingular_singularPart P ν).restrict C).mono_ac
      Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  exact (Measure.eq_rnDeriv (Measure.measurable_rnDeriv P ν) hs hadd).symm

end Restrict

section Transfer

variable {d : ℕ} {T : ℝ}

theorem preimage_cell_compl (d : ℕ) (T : ℝ) :
    cylSecIco d ⁻¹' (Ioo 0 T ×ˢ cubeIco d)ᶜ =
      (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ := by
  ext z
  simp only [mem_preimage, mem_compl_iff, mem_prod, mem_univ, and_true, cylSecIco_apply]
  rw [and_iff_left (cubeSecIco_mem d z.2)]

/-- For a finite measure `P` on the torus cylinder carried by the open cylinder, the density of
`P.map cylSecIco` against `volume`, read through the section, is that of `P` against the
cylinder measure. -/
theorem rnDeriv_map_cylSecIco (P : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure P]
    (hP : P (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    ∀ᵐ x ∂cylinderMeasure d T,
      (P.map (cylSecIco d)).rnDeriv volume (cylSecIco d x) = P.rnDeriv (cylinderMeasure d T) x := by
  have hemb := measurableEmbedding_cylSecIco d
  have hmp := cylSecIco_measurePreserving d T
  have hC : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  have h1 := hemb.rnDeriv_map P (cylinderMeasure d T)
  rw [hmp.map_eq] at h1
  have hPC : (P.map (cylSecIco d)) (Ioo 0 T ×ˢ cubeIco d)ᶜ = 0 := by
    rw [Measure.map_apply hemb.measurable hC.compl, preimage_cell_compl]
    exact hP
  have h2 := rnDeriv_restrict_right (P.map (cylSecIco d)) (volume : Measure (ℝ × (Fin d → ℝ)))
    hC hPC
  have h3 := hmp.quasiMeasurePreserving.ae h2
  filter_upwards [h1, h3] with x hx1 hx3
  rw [← hx1]
  exact hx3.symm

/-- `variation = positive part + negative part`, for the Jordan decomposition. -/
theorem jordan_parts_carried (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    τ.toJordanDecomposition.posPart (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0 ∧
      τ.toJordanDecomposition.negPart (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0 := by
  have hvar : τ.variation = τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    rfl
  rw [hvar] at hτ
  simp only [Measure.add_apply, add_eq_zero] at hτ
  exact hτ

/-- **The density of the absolutely continuous part across the section.** -/
theorem rnDeriv_signedToCube (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    ∀ᵐ x ∂cylinderMeasure d T,
      (signedToCube d τ).rnDeriv volume (cylSecIco d x) =
        τ.rnDeriv (cylinderMeasure d T) x := by
  obtain ⟨hp, hn⟩ := jordan_parts_carried (T := T) τ hτ
  obtain ⟨e1, e2⟩ := toJordanDecomposition_map τ (measurableEmbedding_cylSecIco d)
  filter_upwards [rnDeriv_map_cylSecIco (T := T) τ.toJordanDecomposition.posPart hp,
    rnDeriv_map_cylSecIco (T := T) τ.toJordanDecomposition.negPart hn] with x hx1 hx2
  unfold SignedMeasure.rnDeriv signedToCube
  rw [e1, e2, hx1, hx2]

/-- **The converse of `negPart_signedToCube`.** -/
theorem negPart_of_signedToCube (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    {f : ℝ × (Fin d → ℝ) → ℝ≥0∞}
    (h : (signedToCube d τ).toJordanDecomposition.negPart =
      (volume : Measure (ℝ × (Fin d → ℝ))).withDensity f) :
    τ.toJordanDecomposition.negPart =
      (cylinderMeasure d T).withDensity (fun x => f (cylSecIco d x)) := by
  obtain ⟨-, hn⟩ := jordan_parts_carried (T := T) τ hτ
  have hemb := measurableEmbedding_cylSecIco d
  have hmp := cylSecIco_measurePreserving d T
  have hC : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  obtain ⟨-, e2⟩ := toJordanDecomposition_map τ hemb
  have hW : ((volume : Measure (ℝ × (Fin d → ℝ))).withDensity f) (Ioo 0 T ×ˢ cubeIco d)ᶜ = 0 := by
    rw [← h, signedToCube, e2, Measure.map_apply hemb.measurable hC.compl, preimage_cell_compl]
    exact hn
  have hWC : ((volume : Measure (ℝ × (Fin d → ℝ))).withDensity f).restrict
      (Ioo 0 T ×ˢ cubeIco d) = (volume : Measure (ℝ × (Fin d → ℝ))).withDensity f :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hW)
  ext A hA
  have hB : MeasurableSet (cylQ d ⁻¹' A) := (measurable_cylQ d) hA
  have hpre : cylSecIco d ⁻¹' (cylQ d ⁻¹' A) = A := by
    rw [← preimage_comp]
    have : cylQ d ∘ cylSecIco d = id := funext (cylQ_cylSecIco d)
    rw [this, preimage_id]
  have step1 : τ.toJordanDecomposition.negPart A =
      ((volume : Measure (ℝ × (Fin d → ℝ))).withDensity f) (cylQ d ⁻¹' A) := by
    rw [← h, signedToCube, e2, Measure.map_apply hemb.measurable hB, hpre]
  have step2 : ((volume : Measure (ℝ × (Fin d → ℝ))).withDensity f) (cylQ d ⁻¹' A) =
      ∫⁻ y in cylQ d ⁻¹' A, f y ∂((volume : Measure (ℝ × (Fin d → ℝ))).restrict
        (Ioo 0 T ×ˢ cubeIco d)) := by
    conv_lhs => rw [← hWC]
    rw [restrict_withDensity hC, withDensity_apply _ hB]
  have step3 := hmp.setLIntegral_comp_preimage_emb hemb f (cylQ d ⁻¹' A)
  rw [hpre] at step3
  rw [step1, step2, ← step3, withDensity_apply _ hA]

/-- If the singular part of `signedToCube d τ` against `volume` is nonnegative, the negative
part of `τ` has the density `(-rnDeriv)⁺` against the cylinder measure, read through the
section. -/
theorem negPart_eq_withDensity_of_singularPart_nonneg_signedToCube
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (h : ∀ A : Set (ℝ × (Fin d → ℝ)), MeasurableSet A →
      0 ≤ (signedToCube d τ).singularPart (volume : Measure (ℝ × (Fin d → ℝ))) A) :
    τ.toJordanDecomposition.negPart =
      (cylinderMeasure d T).withDensity
        (fun x => ENNReal.ofReal (-((signedToCube d τ).rnDeriv volume (cylSecIco d x)))) := by
  have h1 := negPart_eq_withDensity_of_singularPart_nonneg (signedToCube d τ)
    (volume : Measure (ℝ × (Fin d → ℝ))) h
  exact negPart_of_signedToCube (T := T) τ hτ
    (f := fun y => ENNReal.ofReal (-((signedToCube d τ).rnDeriv volume y))) h1

/-- **Nonnegativity of the singular part across the section.** -/
theorem singularPartNonneg_signedToCube_iff (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    (∀ A : Set (ℝ × (Fin d → ℝ)), MeasurableSet A →
      0 ≤ (signedToCube d τ).singularPart (volume : Measure (ℝ × (Fin d → ℝ))) A) ↔
    ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A := by
  constructor
  · intro h
    have h1 := negPart_eq_withDensity_of_singularPart_nonneg_signedToCube τ hτ h
    refine singularPart_nonneg_of_negPart τ (cylinderMeasure d T) ?_
    rw [h1]
    exact withDensity_absolutelyContinuous _ _
  · intro h
    have h1 := negPart_eq_withDensity_of_singularPart_nonneg τ (cylinderMeasure d T) h
    have h2 := negPart_signedToCube (T := T) τ h1
    refine singularPart_nonneg_of_negPart _ (volume : Measure (ℝ × (Fin d → ℝ))) ?_
    rw [h2]
    exact withDensity_absolutelyContinuous _ _

end Transfer

end

end AnalysisBase.Domains
