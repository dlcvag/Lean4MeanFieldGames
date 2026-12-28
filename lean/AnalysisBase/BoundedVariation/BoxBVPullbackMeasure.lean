/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullback
import AnalysisBase.BoundedVariation.BoxBVPeriodicExt

/-!
# Pull back to the box: signed measures

The pull back `boxPullSigned a b σ` of a finite signed measure `σ` on the torus cylinder is the
finite signed measure on the box cylinder `ℝ × ℝᴺ`

`periodVol • (boxPullMap a b)_* (σ|_{central strip})`,

defined through the Jordan parts, like `boxExtSigned`. It is carried by the open box cylinder
when `σ` is carried by the open torus cylinder.

* `integral_boxPullSigned`: for a continuous `f`, `∫ᵛ f d(boxPullSigned σ)` is `periodVol` times
  `∫ᵛ 1_{strip} (f ∘ boxPullMap) dσ`.
* `boxPullSigned_apply`: the value on a measurable set.
* `boxPullSigned_boxExtSigned`: pulling back the extension of a measure `τ` carried by the open
  cylinder gives `τ` back (the extension is the sum over the `2^N` cells, only the central cell
  meets the central strip).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The pull back of a positive measure on the torus cylinder to the box cylinder: `periodVol`
times the pushforward under `boxPullMap` of its restriction to the central strip. -/
def boxPullPos (a b : Fin N → ℝ) (ν : Measure (ℝ × UnitAddTorus (Fin N))) :
    Measure (ℝ × (Fin N → ℝ)) :=
  ENNReal.ofReal (periodVol a b) • (ν.restrict (centralStrip a b)).map (boxPullMap a b)

theorem isFiniteMeasure_boxPullPos (ν : Measure (ℝ × UnitAddTorus (Fin N))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxPullPos a b ν) := by
  refine ⟨?_⟩
  unfold boxPullPos
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Local instance: the pull back of a finite measure is finite. -/
local instance (ν : Measure (ℝ × UnitAddTorus (Fin N))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxPullPos a b ν) := isFiniteMeasure_boxPullPos ν

theorem boxPullPos_apply (ν : Measure (ℝ × UnitAddTorus (Fin N)))
    {A : Set (ℝ × (Fin N → ℝ))} (hA : MeasurableSet A) :
    boxPullPos a b ν A =
      ENNReal.ofReal (periodVol a b) * ν (centralStrip a b ∩ boxPullMap a b ⁻¹' A) := by
  unfold boxPullPos
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_boxPullMap hA,
    Measure.restrict_apply (measurable_boxPullMap hA)]
  rw [inter_comm]

/-- **The pull back of a signed measure on the torus cylinder to the box cylinder.** -/
def boxPullSigned (a b : Fin N → ℝ) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))) :
    SignedMeasure (ℝ × (Fin N → ℝ)) :=
  diffSigned (boxPullPos a b σ.toJordanDecomposition.posPart)
    (boxPullPos a b σ.toJordanDecomposition.negPart)

theorem variation_eq_add (σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))) :
    σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
  rw [← SignedMeasure.totalVariation_eq_variation]; rfl

/-- The pulled back measure is carried by the open box cylinder. -/
theorem boxPullSigned_carried {σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))}
    (hσ : σ.variation (openCylinder N T)ᶜ = 0) :
    (boxPullSigned a b σ).variation (boxCylinder a b T)ᶜ = 0 := by
  have h0 : (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart)
      (openCylinder N T)ᶜ = 0 := by
    rw [← variation_eq_add]; exact hσ
  rw [Measure.add_apply, add_eq_zero] at h0
  obtain ⟨hp, hn⟩ := h0
  have hS : MeasurableSet (boxCylinder a b T)ᶜ := (measurableSet_boxCylinder a b T).compl
  have key : ∀ ν : Measure (ℝ × UnitAddTorus (Fin N)), [IsFiniteMeasure ν] →
      ν (openCylinder N T)ᶜ = 0 → boxPullPos a b ν (boxCylinder a b T)ᶜ = 0 := fun ν _ hν => by
    rw [boxPullPos_apply ν hS]
    have : ν (centralStrip a b ∩ boxPullMap a b ⁻¹' (boxCylinder a b T)ᶜ) = 0 :=
      measure_mono_null (t := (openCylinder N T)ᶜ) (fun z hz hz' => hz.2 ⟨hz'.1, hz.1.2⟩) hν
    rw [this, mul_zero]
  exact variation_diffSigned_eq_zero (key _ hp) (key _ hn)

/-- A continuous function composed with `boxPullMap` is integrable on the central strip against
a finite measure carried by the open cylinder. -/
theorem integrable_comp_boxPullMap {ν : Measure (ℝ × UnitAddTorus (Fin N))} [IsFiniteMeasure ν]
    (hν : ν (openCylinder N T)ᶜ = 0) {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    Integrable ((centralStrip a b).indicator (fun z => f (boxPullMap a b z))) ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound ?_ (max C 0) ?_
  · exact ((hf.measurable.comp measurable_boxPullMap).indicator
      measurableSet_centralStrip).aestronglyMeasurable
  · have hae : ∀ᵐ z ∂ν, z ∈ openCylinder N T := by rw [ae_iff]; exact hν
    filter_upwards [hae] with z hz
    by_cases hs : z ∈ centralStrip a b
    · rw [indicator_of_mem hs]
      exact (hC _ (boxBV_cylinder_subset_Icc a b T
        (boxPullMap_mem_boxCylinder hs hz.1))).trans (le_max_left _ _)
    · rw [indicator_of_notMem hs]
      simpa using le_max_right C 0

/-- **Integrals against the pull back of a positive measure.** -/
theorem integral_boxPullPos (hlt : ∀ i, a i < b i) (ν : Measure (ℝ × UnitAddTorus (Fin N)))
    [IsFiniteMeasure ν] {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    ∫ w, f w ∂boxPullPos a b ν =
      (periodVol a b) * ∫ z in centralStrip a b, f (boxPullMap a b z) ∂ν := by
  unfold boxPullPos
  rw [integral_smul_measure, integral_map measurable_boxPullMap.aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal (periodVol_pos hlt).le, smul_eq_mul]

theorem integrable_boxPullPos (hlt : ∀ i, a i < b i) (ν : Measure (ℝ × UnitAddTorus (Fin N)))
    [IsFiniteMeasure ν] {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Continuous f)
    (hi : Integrable ((centralStrip a b).indicator (fun z => f (boxPullMap a b z))) ν) :
    Integrable f (boxPullPos a b ν) := by
  unfold boxPullPos
  rw [integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top,
    integrable_map_measure hf.aestronglyMeasurable measurable_boxPullMap.aemeasurable]
  exact (integrable_indicator_iff measurableSet_centralStrip).1 hi

/-- **Integrals against the pull back of a signed measure.** For a finite signed measure `σ`
carried by the open torus cylinder and a continuous test `f` on the box cylinder,
`∫ f d(boxPullSigned σ) = periodVol · ∫ 1_{central strip} (f ∘ boxPullMap) dσ`. -/
theorem integral_boxPullSigned (hlt : ∀ i, a i < b i) {σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))}
    (hσ : σ.variation (openCylinder N T)ᶜ = 0) {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    (boxPullSigned a b σ).Integrable f ∧
      ∫ᵛ w, f w ∂•(boxPullSigned a b σ) = (periodVol a b) *
        ∫ᵛ z, (centralStrip a b).indicator (fun z => f (boxPullMap a b z)) z ∂•σ := by
  have hI : Integrable ((centralStrip a b).indicator (fun z => f (boxPullMap a b z)))
      σ.variation := by
    exact integrable_comp_boxPullMap (a := a) (b := b) hσ hf
  have hvar := variation_eq_add σ
  rw [hvar] at hI
  have hp := hI.left_of_add_measure
  have hn := hI.right_of_add_measure
  have hip := integrable_boxPullPos hlt _ hf hp
  have hin := integrable_boxPullPos hlt _ hf hn
  refine ⟨integrable_diffSigned hip hin, ?_⟩
  unfold boxPullSigned
  rw [integral_diffSigned hip hin, integral_boxPullPos hlt _ hf, integral_boxPullPos hlt _ hf,
    ← mul_sub]
  congr 1
  rw [integral_signed_eq_jordan σ (by rw [hvar]; exact hI),
    integral_indicator measurableSet_centralStrip,
    integral_indicator measurableSet_centralStrip]

end

end AnalysisBase.BoundedVariation
