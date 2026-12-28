/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Challenge: time-space shifts of the cylinder, time lines and Jensen in time

Target statements for `AnalysisBase.Domains.CylinderShiftJensen`: shifts `(t, x) ↦ (t + s, x + y)`
of the cylinder `(0, T) × 𝕋ᵈ`, a.e. statements on time lines, Jensen's inequality in time, and
spatial translation of a signed measure on the cylinder.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Domains

section Shift

variable {d : ℕ} {T s : ℝ}

/-- For `0 ≤ s`, `(t, x) ↦ (t + s, x + y)` carries the cylinder of height `T - s` measure
preservingly onto the part of the cylinder of height `T` above `s`. -/
theorem measurePreserving_cylinderShift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) ((cylinderMeasure d T).restrict {z | s < z.1}) := by
  sorry

/-- A function in `Lᵖ` of the cylinder of height `T`, shifted by `(s, y)`, is in `Lᵖ` of the
cylinder of height `T - s`. -/
theorem memLp_cylinderShift {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d)) {p : ℝ≥0∞} {f : ℝ × UnitAddTorus (Fin d) → F}
    (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y)) p
      (cylinderMeasure d (T - s)) := by
  sorry

/-- An integrable function on the cylinder of height `T`, shifted by `(s, y)`, is integrable on
the cylinder of height `T - s`. -/
theorem integrable_cylinderShift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) := by
  sorry

/-- An a.e. strongly measurable function on the cylinder of height `T`, shifted by `(s, y)`, is
a.e. strongly measurable on the cylinder of height `T - s`. -/
theorem aestronglyMeasurable_cylinderShift {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d)) {f : ℝ × UnitAddTorus (Fin d) → F}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) := by
  sorry

/-- A nonnegative integrable function has a smaller shifted integral on the shorter
cylinder. -/
theorem integral_cylinderShift_le (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      ∫ z, f z ∂cylinderMeasure d T := by
  sorry

/-- A nonnegative integrable function has a smaller integral on the cylinder of height
`T - s`. -/
theorem integral_cylinderMeasure_sub_le {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hs : 0 ≤ s)
    (hf : Integrable f (cylinderMeasure d T)) (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f z ∂cylinderMeasure d (T - s)) ≤ ∫ z, f z ∂cylinderMeasure d T := by
  sorry

/-- An integrable function vanishing a.e. at times `t ≥ T - s` has the same integral on the
cylinders of heights `T` and `T - s`. -/
theorem integral_cylinderMeasure_eq_sub_of_ae_zero (hs : 0 ≤ s)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ} (hF : Integrable F (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → F z = 0) :
    (∫ z, F z ∂cylinderMeasure d T) = ∫ z, F z ∂cylinderMeasure d (T - s) := by
  sorry

end Shift

/-- An a.e. statement on the cylinder holds on almost every time line. -/
theorem ae_ae_time_of_ae_cylinder {d : ℕ} {T : ℝ} {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ x ∂torusMeasure d, ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), P (r, x) := by
  sorry

/-- **Jensen in time**: for `1 < p` and `f ≥ 0` with `f ^ p` integrable on `(0, T)`,
`(∫₀ᵀ f)^p ≤ T^(p-1) ∫₀ᵀ f^p`. -/
theorem rpow_setIntegral_Ioo_le {T p : ℝ} (hT : 0 < T) (hp : 1 < p) {f : ℝ → ℝ}
    (hf0 : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ f r)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)))
    (hfi : Integrable (fun r => f r ^ p) (volume.restrict (Ioo (0 : ℝ) T))) :
    (∫ r in Ioo (0 : ℝ) T, f r) ^ p ≤ T ^ (p - 1) * ∫ r in Ioo (0 : ℝ) T, f r ^ p := by
  sorry

section Translate

variable {d : ℕ} {T : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The density, with respect to `cylinderMeasure d T`, of the signed measure translated by
`(t, x) ↦ (t, x - y)` is the translated density. -/
theorem rnDeriv_map_spaceShift (y : UnitAddTorus (Fin d)) :
    SignedMeasure.rnDeriv (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y)))
        (cylinderMeasure d T)
      =ᵐ[cylinderMeasure d T] fun z => τ.rnDeriv (cylinderMeasure d T) (z.1, z.2 + y) := by
  sorry

/-- If the singular part of `τ` with respect to `cylinderMeasure d T` is nonnegative, so is that
of its spatial translate. -/
theorem singularPart_map_spaceShift_nonneg (y : UnitAddTorus (Fin d))
    (hsing : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    0 ≤ SignedMeasure.singularPart (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y)))
      (cylinderMeasure d T) A := by
  sorry

end Translate

end AnalysisBase.Domains
