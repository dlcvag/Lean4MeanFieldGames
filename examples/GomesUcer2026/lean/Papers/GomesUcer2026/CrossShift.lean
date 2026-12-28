/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.ShiftedTest
import Papers.GomesUcer2026.BulkBound

/-!
# Shifted integrals for `cross-estimate`

The proof of `cross-estimate` (`main.tex` 1912–1947) integrates over `(0,T-s) × 𝕋^d`, which is
`cylinderMeasure d (T - s)`, functions of `(t + s, x + y)`. This file collects the measure
theory: the map `(t, x) ↦ (t + s, x + y)` carries the cylinder of height `T - s` measure
preservingly onto the part of the cylinder of height `T` above `s`, hence shifted functions keep
their integrability and nonnegative shifted integrals are bounded by the unshifted ones.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.Sobolev.CylinderGluing

namespace Papers.GomesUcer2026

noncomputable section

section ShiftMeasure

variable {d : ℕ} {T s : ℝ}

/-- `(t, x) ↦ (t + s, x + y)` carries the cylinder of height `T - s` onto the part of the
cylinder of height `T` above `s`. -/
theorem measurePreserving_shift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun z : Q d => (z.1 + s, z.2 + y)) (cylinderMeasure d (T - s))
      ((cylinderMeasure d T).restrict {z | s < z.1}) :=
  (measurePreserving_timeShift hs).comp (measurePreserving_spaceShift (T - s) y)

theorem memLp_shifted {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {p : ℝ≥0∞} {f : Q d → F}
    (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun z : Q d => f (z.1 + s, z.2 + y)) p (cylinderMeasure d (T - s)) :=
  (hf.mono_measure Measure.restrict_le_self).comp_measurePreserving (measurePreserving_shift hs y)

theorem integrable_shifted (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) {f : Q d → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun z : Q d => f (z.1 + s, z.2 + y)) (cylinderMeasure d (T - s)) :=
  (measurePreserving_shift hs y).integrable_comp_of_integrable
    (hf.mono_measure Measure.restrict_le_self)

theorem aestronglyMeasurable_shifted {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d)) {f : Q d → F}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z : Q d => f (z.1 + s, z.2 + y)) (cylinderMeasure d (T - s)) :=
  (hf.mono_measure Measure.restrict_le_self).comp_measurePreserving (measurePreserving_shift hs y)

/-- A nonnegative integrable function has smaller shifted integral on the shorter cylinder. -/
theorem integral_shifted_le (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) {f : Q d → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤ ∫ z, f z ∂cylinderMeasure d T := by
  let e : Q d ≃ᵐ Q d := (MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.addRight y)
  have hmp := measurePreserving_shift (T := T) hs y
  have h1 : (∫ z, f (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) =
      ∫ z in {z | s < z.1}, f z ∂cylinderMeasure d T :=
    hmp.integral_comp e.measurableEmbedding f
  rw [h1]
  exact setIntegral_le_integral hf h0

/-- Unshifted integrands are integrable on the shorter cylinder. -/
theorem integrable_sub {f : Q d → ℝ} (hs : 0 ≤ s) (hf : Integrable f (cylinderMeasure d T)) :
    Integrable f (cylinderMeasure d (T - s)) :=
  hf.mono_measure (cylinderMeasure_sub_le hs)

theorem aestronglyMeasurable_sub {f : Q d → ℝ} (hs : 0 ≤ s)
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable f (cylinderMeasure d (T - s)) :=
  hf.mono_measure (cylinderMeasure_sub_le hs)

theorem integral_sub_le {f : Q d → ℝ} (hs : 0 ≤ s) (hf : Integrable f (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f z ∂cylinderMeasure d (T - s)) ≤ ∫ z, f z ∂cylinderMeasure d T :=
  integral_mono_measure (cylinderMeasure_sub_le hs) h0 hf

/-- An integrable function vanishing after the seam has the same integral on the two
cylinders. -/
theorem integral_eq_sub_of_ae_zero (hs : 0 ≤ s) {F : Q d → ℝ}
    (hF : Integrable F (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → F z = 0) :
    (∫ z, F z ∂cylinderMeasure d T) = ∫ z, F z ∂cylinderMeasure d (T - s) := by
  have h := integral_add_compl (measurableSet_lt_sub T s) hF
  have h2 : (∫ x in {z : Q d | z.1 < T - s}ᶜ, F x ∂cylinderMeasure d T) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero (by
      filter_upwards [h0] with z hz hzc using hz (not_lt.1 hzc))
  rw [← h, h2, add_zero, ← cylinderMeasure_sub_eq hs]

end ShiftMeasure

end

end Papers.GomesUcer2026
