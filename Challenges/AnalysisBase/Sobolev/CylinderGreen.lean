/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Classical Green formulas on the cylinder and the periodic cell

The time formulas integrate the one-dimensional integration by parts of Brezis,
Corollary 8.10, p. 215, equation (11), over the normalized spatial torus, keeping both time
boundary terms. Absolute continuity of temporal fibres and every product integrability are
hypotheses, so no totalized integral hides a missing assumption. The spatial formulas use
coordinatewise integration by parts with periodic endpoint cancellation on the unit cell
`(0, 1]ᵈ`; no spatial boundary term remains.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev.CylinderGreen

/-- Green's formula using specified derivative fields.  The fields agree almost
 everywhere with actual derivatives of the absolutely continuous time representatives. -/
theorem green {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
    (hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
    (hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)
    (hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)
    (huv : Integrable (fun z => u z * dv z) (cylinderMeasure d T))
    (hvu : Integrable (fun z => du z * v z) (cylinderMeasure d T))
    (hzero : Integrable (fun x => u (0, x) * v (0, x)) (torusMeasure d))
    (hterm : Integrable (fun x => u (T, x) * v (T, x)) (torusMeasure d)) :
    (∫ z, u z * dv z ∂cylinderMeasure d T) =
      (∫ x, u (T, x) * v (T, x) ∂torusMeasure d) -
      (∫ x, u (0, x) * v (0, x) ∂torusMeasure d) -
      ∫ z, du z * v z ∂cylinderMeasure d T := by
  sorry

/-- Conjugate-exponent data ensure every product in Green's formula is integrable.
This is a representative-level statement, not yet a trace theorem for the weak graph. -/
theorem green_holder {d : ℕ} {T : ℝ} {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    (hT : 0 ≤ T) {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
    (hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
    (hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)
    (hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)
    (huLp : MemLp u p (cylinderMeasure d T)) (hvLp : MemLp v q (cylinderMeasure d T))
    (hduLp : MemLp du p (cylinderMeasure d T)) (hdvLp : MemLp dv q (cylinderMeasure d T))
    (hu0 : MemLp (fun x => u (0, x)) p (torusMeasure d))
    (hv0 : MemLp (fun x => v (0, x)) q (torusMeasure d))
    (huT : MemLp (fun x => u (T, x)) p (torusMeasure d))
    (hvT : MemLp (fun x => v (T, x)) q (torusMeasure d)) :
    (∫ z, u z * dv z ∂cylinderMeasure d T) =
      (∫ x, u (T, x) * v (T, x) ∂torusMeasure d) -
      (∫ x, u (0, x) * v (0, x) ∂torusMeasure d) -
      ∫ z, du z * v z ∂cylinderMeasure d T := by
  sorry

/-- Green's formula for two periodic C¹ Euclidean-extension tests.
All cylinder and boundary products are integrable by compactness, without extra hypotheses. -/
theorem green_c1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : C1PeriodicTest d) :
    (∫ z, u.toCylinder z * v.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, u.toCylinder (T, x) * v.toCylinder (T, x) ∂torusMeasure d) -
      (∫ x, u.toCylinder (0, x) * v.toCylinder (0, x) ∂torusMeasure d) -
      ∫ z, u.timeDeriv z * v.toCylinder z ∂cylinderMeasure d T := by
  sorry

/-- A C¹ periodic Euclidean derivative has zero integral over the full cell. -/
theorem integral_partialDeriv_eq_zero_c1 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfp : IsPeriodic f) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x) = 0 := by
  sorry

/-- Full-cell integration by parts for C¹ periodic Euclidean functions.
The proof uses coordinate Fubini, the fundamental theorem of calculus and the product rule. -/
theorem periodic_cell_integration_by_parts_c1 {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x * g x) =
      -(∫ x in euclideanCell d, f x * partialDeriv i g x) := by
  sorry

/-- Spatial Green's formula on the full cylinder for C¹ periodic tests; no spatial face remains. -/
theorem spatial_green_c1 {d : ℕ} (T : ℝ) (u v : C1PeriodicTest d) (i : Fin d) :
    (∫ z, u.spaceDeriv i z * v.toCylinder z ∂cylinderMeasure d T) =
      -(∫ z, u.toCylinder z * v.spaceDeriv i z ∂cylinderMeasure d T) := by
  sorry

end AnalysisBase.Sobolev.CylinderGreen
