/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierShift
import AnalysisBase.BoundedVariation.CylinderBVSliceQuot
import AnalysisBase.Sobolev.CylinderGluing

/-!
# Shifts of the cylinder: quasi-measure preservation and translated integrals

The point `z + v` of the cylinder, `shiftPt d z v = (t + v₁, [x̃ + v₂])`, is the translation of
`z` by `(v₁, [v₂])`. This file records:

* `shiftPt_eq_add`: `shiftPt d z v = (z.1 + v.1, z.2 + [v₂])`;
* `quasiMeasurePreserving_shiftPt`, `quasiMeasurePreserving_shiftPt_prod`: for fixed `z`, and on
  the product `(cylinder × (ℝ × ℝᵈ))`, the map `(z, v) ↦ z + v` is quasi measure preserving into
  `volume × 𝕋ᵈ`. This is what makes `ω ↦ F (z + v)` a.e. measurable on the product for an a.e.
  measurable `F`, the measurability step of `mollification-Lqm-bound-calculation`;
* `lintegral_translate_le`: `∫_{Q_{T-s}} G(t+s, x+y) ≤ ∫_{Q_T} G` for `s ≥ 0`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

theorem torusQuotient_add (a b : EuclideanSpace ℝ (Fin d)) :
    torusQuotient d (a + b) = torusQuotient d a + torusQuotient d b := by
  ext i
  simp [torusQuotient]

theorem shiftPt_eq_add (z : ℝ × UnitAddTorus (Fin d)) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftPt d z v = (z.1 + v.1, z.2 + torusQuotient d v.2) := by
  simp only [shiftPt, torusQuotient_add]
  rw [show torusQuotient d (torusSection d z.2) = z.2 from quotient_section d z.2]

theorem quasiMeasurePreserving_liftMap_univ :
    QuasiMeasurePreserving (liftMap d) (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
      (volume.prod (torusMeasure d)) := by
  have h := quasiMeasurePreserving_liftMap (d := d) univ
  rw [Measure.restrict_univ] at h
  rw [Measure.volume_eq_prod]
  exact h

/-- For fixed `z`, `v ↦ z + v` is quasi measure preserving into `volume × 𝕋ᵈ`. -/
theorem quasiMeasurePreserving_shiftPt (z : ℝ × UnitAddTorus (Fin d)) :
    QuasiMeasurePreserving (shiftPt d z)
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (volume.prod (torusMeasure d)) :=
  quasiMeasurePreserving_liftMap_univ.comp
    (measurePreserving_add_left (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
      (cylinderSection d z)).quasiMeasurePreserving

/-- On the product of the cylinder with `ℝ × ℝᵈ`, `(z, v) ↦ z + v` is quasi measure preserving
into `volume × 𝕋ᵈ`. -/
theorem quasiMeasurePreserving_shiftPt_prod (T : ℝ) :
    QuasiMeasurePreserving
      (fun p : (ℝ × UnitAddTorus (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) => shiftPt d p.1 p.2)
      ((cylinderMeasure d T).prod volume) (volume.prod (torusMeasure d)) := by
  set D0 : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo 0 T ×ˢ cell d with hD0
  have h1 : MeasurePreserving (fun p : (ℝ × UnitAddTorus (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => (cylinderSection d p.1, p.2))
      ((cylinderMeasure d T).prod volume) ((volume.restrict D0).prod volume) :=
    (measurePreserving_cylinderSection T).prod (MeasurePreserving.id volume)
  have h2 : QuasiMeasurePreserving (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => p.1 + p.2) (volume.prod volume) volume := by
    have e : MeasurePreserving (fun z : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => (z.1, z.1 + z.2)) (volume.prod volume)
        (volume.prod volume) := measurePreserving_prod_add volume volume
    exact (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
      e.quasiMeasurePreserving
  have h3 : QuasiMeasurePreserving (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => p.1 + p.2) ((volume.restrict D0).prod volume) volume :=
    h2.mono_left (Measure.AbsolutelyContinuous.prod
      (Measure.restrict_le_self.absolutelyContinuous) (Measure.AbsolutelyContinuous.refl _))
  exact quasiMeasurePreserving_liftMap_univ.comp (h3.comp h1.quasiMeasurePreserving)

/-- **Translated integrals.** For `s ≥ 0`,
`∫_{Q_{T-s}} G(t + s, x + y) dz ≤ ∫_{Q_T} G dz`. -/
theorem lintegral_translate_le {T s : ℝ} (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    (G : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞) :
    ∫⁻ z, G (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s) ≤ ∫⁻ z, G z ∂cylinderMeasure d T := by
  set φ : ℝ × UnitAddTorus (Fin d) → ℝ × UnitAddTorus (Fin d) := fun z => (z.1 + s, z.2 + y)
    with hφ
  have hmp : MeasurePreserving φ (volume.prod (torusMeasure d)) (volume.prod (torusMeasure d)) :=
    (measurePreserving_add_right (volume : Measure ℝ) s).prod
      (measurePreserving_add_right (torusMeasure d) y)
  have hemb : MeasurableEmbedding φ :=
    (Homeomorph.addRight s).measurableEmbedding.prodMap
      (Homeomorph.addRight y).measurableEmbedding
  have hpre : φ ⁻¹' (Ioo s T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) =
      Ioo 0 (T - s) ×ˢ (univ : Set (UnitAddTorus (Fin d))) := by
    ext z
    simp only [hφ, mem_preimage, mem_prod, mem_Ioo, mem_univ, and_true]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrest := hmp.restrict_preimage_emb hemb (Ioo s T ×ˢ (univ : Set (UnitAddTorus (Fin d))))
  rw [hpre] at hrest
  rw [cylinderMeasure_eq_restrict, cylinderMeasure_eq_restrict]
  calc ∫⁻ z, G (φ z) ∂(volume.prod (torusMeasure d)).restrict
        (Ioo 0 (T - s) ×ˢ (univ : Set (UnitAddTorus (Fin d))))
      = ∫⁻ z, G z ∂(volume.prod (torusMeasure d)).restrict
        (Ioo s T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) := hrest.lintegral_comp_emb hemb G
    _ ≤ _ := lintegral_mono_set (prod_mono (Ioo_subset_Ioo_left hs) subset_rfl)

/-- An almost everywhere property on the cylinder `(0,T) × 𝕋ᵈ` holds at `z + v` for a.e. `v`
with `0 < t + v₁ < T`. -/
theorem ae_shiftPt_of_ae {T : ℝ} {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (h : ∀ᵐ z' ∂cylinderMeasure d T, P z') (z : ℝ × UnitAddTorus (Fin d)) :
    ∀ᵐ v ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      (shiftPt d z v).1 ∈ Ioo 0 T → P (shiftPt d z v) := by
  rw [cylinderMeasure_eq_restrict] at h
  have h1 := (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).1 h
  have h2 := (quasiMeasurePreserving_shiftPt z).ae h1
  filter_upwards [h2] with v hv hv1
  exact hv ⟨hv1, mem_univ _⟩

end

end AnalysisBase.BoundedVariation
