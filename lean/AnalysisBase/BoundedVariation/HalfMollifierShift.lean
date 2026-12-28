/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierAe
import AnalysisBase.BoundedVariation.TerminalExtension

/-!
# Shifted integrals for the half mollification (Tonelli on the lifted cylinder)

The bound of `main.tex` 2545-2557 (`mollification-Lqm-bound-calculation`) exchanges the order of
the integrals in `∫_Q m(z) ∫ k(v) F(z + v) dv dz`, where `z + v` is the point of the cylinder
`ℝ × 𝕋ᵈ` obtained by adding `v ∈ ℝ × ℝᵈ` to the Euclidean section of `z`. All the functions
that move along with `v` are lifted periodically, and Tonelli's theorem is applied on the product
of the fundamental domain with `ℝ × ℝᵈ`; only the almost everywhere measurability of the lift
of the shifted function is needed (no joint measurability of the integrand in the four variables
beyond that).

* `shiftPt`: the point `(t + v₁, [x̃ + v₂])` of the cylinder;
* `aemeasurable_liftMap`: the lift of an a.e. measurable function on the cylinder is a.e.
  measurable on `ℝ × ℝᵈ`;
* `lintegral_cylinder_eq`: integrals over the cylinder as integrals over the fundamental
  domain `(0,T) × [0,1)ᵈ`;
* `lintegral_shift_swap`: Tonelli for `∫⁻_z m(z) ∫⁻_v k(v) f(z + v)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The properties of a half kernel `k` used for the shifted integrals: nonnegative, continuous
with compact support, of integral one and supported in the time window `[0, T]`. -/
structure IsHalfKernel (T : ℝ) (k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ k v
  continuous : Continuous k
  compact : HasCompactSupport k
  integral_one : ∫ v, k v = 1
  supp_time : ∀ v, k v ≠ 0 → v.1 ∈ Icc 0 T

theorem IsHalfKernel.integrable {T : ℝ} {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsHalfKernel T k) : Integrable k volume :=
  hk.continuous.integrable_of_hasCompactSupport hk.compact

theorem IsHalfKernel.lintegral_ofReal_eq_one {T : ℝ} {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsHalfKernel T k) : ∫⁻ v, ENNReal.ofReal (k v) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hk.integrable (Eventually.of_forall hk.nonneg),
    hk.integral_one, ENNReal.ofReal_one]

theorem IsHalfKernel.measurable_ofReal {T : ℝ} {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsHalfKernel T k) : Measurable (fun v => ENNReal.ofReal (k v)) :=
  ENNReal.measurable_ofReal.comp hk.continuous.measurable

/-- The point of the cylinder obtained by adding `v ∈ ℝ × ℝᵈ` to the Euclidean section of `z`. -/
def shiftPt (d : ℕ) (z : ℝ × UnitAddTorus (Fin d)) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × UnitAddTorus (Fin d) :=
  (z.1 + v.1, torusQuotient d (torusSection d z.2 + v.2))

/-- The map from the lift to the cylinder, `(t, y) ↦ (t, [y])`. -/
def liftMap (d : ℕ) (w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × UnitAddTorus (Fin d) :=
  (w.1, torusQuotient d w.2)

theorem measurable_liftMap : Measurable (liftMap d) :=
  measurable_fst.prodMk ((torusQuotient_continuous d).measurable.comp measurable_snd)

theorem shiftPt_eq (z : ℝ × UnitAddTorus (Fin d)) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftPt d z v = liftMap d (cylinderSection d z + v) := rfl

theorem liftMap_cylinderSection (z : ℝ × UnitAddTorus (Fin d)) :
    liftMap d (cylinderSection d z) = z := by
  simp only [liftMap, cylinderSection]
  rw [show torusQuotient d (torusSection d z.2) = z.2 from quotient_section d z.2]

theorem periodicLift_eq_comp_liftMap (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    periodicLift f = f ∘ liftMap d := rfl

/-- The lift of a function that is a.e. measurable for `volume` on `ℝ × 𝕋ᵈ` is a.e. measurable
on `ℝ × ℝᵈ`. -/
theorem aemeasurable_liftMap {β : Type*} [MeasurableSpace β] {f : ℝ × UnitAddTorus (Fin d) → β}
    (hf : AEMeasurable f (volume.prod (torusMeasure d))) :
    AEMeasurable (f ∘ liftMap d) (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) := by
  have h := quasiMeasurePreserving_liftMap (d := d) univ
  rw [Measure.restrict_univ] at h
  rw [Measure.volume_eq_prod]
  exact hf.comp_quasiMeasurePreserving h

/-- The measure preserving embedding `cylinderSection`. -/
theorem measurePreserving_cylinderSection (T : ℝ) :
    MeasurePreserving (cylinderSection d) (cylinderMeasure d T)
      (volume.restrict (Ioo 0 T ×ˢ cell d)) := by
  have h := (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (section_measurePreserving d)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h

theorem measurableEmbedding_cylinderSection :
    MeasurableEmbedding (cylinderSection d) :=
  MeasurableEmbedding.id.prodMap (section_measurableEmbedding d)

/-- Integrals over the cylinder are integrals over the fundamental domain `(0,T) × [0,1)ᵈ`. -/
theorem lintegral_comp_cylinderSection (T : ℝ) (G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ z, G (cylinderSection d z) ∂cylinderMeasure d T =
      ∫⁻ w, G w ∂volume.restrict (Ioo 0 T ×ˢ cell d) := by
  have h := measurableEmbedding_cylinderSection (d := d)
  have h2 := h.lintegral_map (μ := cylinderMeasure d T) G
  rw [(measurePreserving_cylinderSection T).map_eq] at h2
  exact h2.symm

/-- A function of the cylinder is integrated through its lift. -/
theorem lintegral_cylinder_eq (T : ℝ) (G : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞) :
    ∫⁻ z, G z ∂cylinderMeasure d T =
      ∫⁻ w, G (liftMap d w) ∂volume.restrict (Ioo 0 T ×ˢ cell d) := by
  rw [← lintegral_comp_cylinderSection]
  refine lintegral_congr fun z => ?_
  simp only [liftMap_cylinderSection]

theorem aemeasurable_add_comp {β : Type*} [MeasurableSpace β]
    {g : ℝ × EuclideanSpace ℝ (Fin d) → β} (hg : AEMeasurable g volume) :
    AEMeasurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
      g (p.1 + p.2)) (volume.prod volume) := by
  have h1 : MeasurePreserving (fun z : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => (z.1, z.1 + z.2)) (volume.prod volume)
      (volume.prod volume) := measurePreserving_prod_add volume volume
  have h2 : QuasiMeasurePreserving (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => p.2) (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_snd
  exact hg.comp_quasiMeasurePreserving (h2.comp h1.quasiMeasurePreserving)

/-- **Tonelli for shifted integrals.** For `m` a.e. measurable on the cylinder, `f` a function on
the cylinder whose lift is a.e. measurable, and `k` measurable,
`∫_z m(z) ∫_v k(v) f(z + v) dv dz = ∫_v k(v) ∫_z m(z) f(z + v) dz dv`. -/
theorem lintegral_shift_swap (T : ℝ) {m : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞}
    (hm : AEMeasurable m (cylinderMeasure d T)) (hm' : ∀ z, m z ≠ ∞)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞} (hf : AEMeasurable (f ∘ liftMap d) volume)
    {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hk : Measurable k) (hk' : ∀ v, k v ≠ ∞) :
    ∫⁻ z, m z * (∫⁻ v : ℝ × EuclideanSpace ℝ (Fin d), k v * f (shiftPt d z v))
        ∂cylinderMeasure d T =
      ∫⁻ v, k v * ∫⁻ z, m z * f (shiftPt d z v) ∂cylinderMeasure d T := by
  set D0 : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo 0 T ×ˢ cell d with hD0
  have hmL : AEMeasurable (m ∘ liftMap d) (volume.restrict D0) := by
    have h := quasiMeasurePreserving_liftMap (d := d) (Ioo 0 T)
    have h1 : AEMeasurable (m ∘ liftMap d)
        ((volume.restrict (Ioo 0 T)).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      (hm.comp_quasiMeasurePreserving h : _)
    refine h1.mono_measure ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hA : AEMeasurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => m (liftMap d p.1) * (k p.2 * f (liftMap d (p.1 + p.2))))
      ((volume.restrict D0).prod volume) := by
    refine (hmL.comp_fst).mul (hk.aemeasurable.comp_snd.mul ?_)
    exact ((aemeasurable_add_comp hf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))
  have eL : ∫⁻ z, m z * (∫⁻ v : ℝ × EuclideanSpace ℝ (Fin d), k v * f (shiftPt d z v))
      ∂cylinderMeasure d T =
      ∫⁻ w, m (liftMap d w) * ∫⁻ v, k v * f (liftMap d (w + v)) ∂volume ∂volume.restrict D0 := by
    rw [← lintegral_comp_cylinderSection T (fun w => m (liftMap d w) *
      ∫⁻ v, k v * f (liftMap d (w + v)) ∂volume)]
    refine lintegral_congr fun z => ?_
    simp only [liftMap_cylinderSection, shiftPt_eq]
  have eR : ∀ v, ∫⁻ z, m z * f (shiftPt d z v) ∂cylinderMeasure d T =
      ∫⁻ w, m (liftMap d w) * f (liftMap d (w + v)) ∂volume.restrict D0 := by
    intro v
    rw [← lintegral_comp_cylinderSection T (fun w => m (liftMap d w) * f (liftMap d (w + v)))]
    refine lintegral_congr fun z => ?_
    simp only [liftMap_cylinderSection, shiftPt_eq]
  simp_rw [eR]
  rw [eL]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict D0) (ν := volume)
    (f := fun w v => m (liftMap d w) * (k v * f (liftMap d (w + v)))) hA
  have hL : ∀ w, m (liftMap d w) * ∫⁻ v, k v * f (liftMap d (w + v)) =
      ∫⁻ v, m (liftMap d w) * (k v * f (liftMap d (w + v))) := fun w =>
    (lintegral_const_mul' _ _ (hm' _)).symm
  have hR : ∀ v, k v * ∫⁻ w, m (liftMap d w) * f (liftMap d (w + v)) ∂volume.restrict D0 =
      ∫⁻ w, m (liftMap d w) * (k v * f (liftMap d (w + v))) ∂volume.restrict D0 := fun v => by
    rw [← lintegral_const_mul' _ _ (hk' v)]
    refine lintegral_congr fun w => ?_
    ring
  simp_rw [hL, hR]
  exact hswap

/-- For fixed `z`, the function `v ↦ f (z + v)` is a.e. measurable if `f` is. -/
theorem aemeasurable_comp_shiftPt {β : Type*} [MeasurableSpace β]
    {f : ℝ × UnitAddTorus (Fin d) → β} (hf : AEMeasurable f (volume.prod (torusMeasure d)))
    (z : ℝ × UnitAddTorus (Fin d)) :
    AEMeasurable (fun v => f (shiftPt d z v)) (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  (aemeasurable_liftMap hf).comp_quasiMeasurePreserving
    (measurePreserving_add_left (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
      (cylinderSection d z)).quasiMeasurePreserving

/-- The extension by the terminal value is a.e. strongly measurable on the whole cylinder
`ℝ × 𝕋ᵈ`. -/
theorem aestronglyMeasurable_extendTerminal {T : ℝ} (hT : 0 < T)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ} {uT : UnitAddTorus (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u (cylinderMeasure d T)) (huT : Measurable uT) :
    AEStronglyMeasurable (extendTerminal T u uT) (volume.prod (torusMeasure d)) := by
  have e : extendTerminal T u uT =
      (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator u +
        (Ici T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator (fun z => uT z.2) := by
    funext z
    simp only [extendTerminal, Pi.add_apply, indicator, mem_prod, mem_Ioo, mem_Ici, mem_univ,
      and_true]
    by_cases h0 : z.1 ≤ 0
    · have h1 : ¬ (0 < z.1) := not_lt.2 h0
      have h2 : ¬ (T ≤ z.1) := not_le.2 (lt_of_le_of_lt h0 hT)
      simp [h0, h1, h2]
    · have h0' : 0 < z.1 := not_le.1 h0
      by_cases h3 : z.1 < T
      · simp [h0, h0', h3, not_le.2 h3]
      · simp [h0, h0', h3, not_lt.1 h3]
  rw [e]
  refine AEStronglyMeasurable.add ?_ ?_
  · rw [aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    have : (volume.prod (torusMeasure d)).restrict (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))
        = cylinderMeasure d T := by
      unfold cylinderMeasure
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]
    exact hu
  · exact (huT.comp measurable_snd).aestronglyMeasurable.indicator
      (measurableSet_Ici.prod MeasurableSet.univ)

end

end AnalysisBase.BoundedVariation
