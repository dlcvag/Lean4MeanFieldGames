/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.WithDensityNonneg
import AnalysisBase.Lp.TestPositivityTorus
import AnalysisBase.Sobolev.CylinderPositivity
import AnalysisBase.BoundedVariation.CylinderSobolevBridge
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.BoundedVariation.CylinderTimeMarginal

/-! # Pointwise sign from nonnegative tests on the cylinder

If `f` is integrable on the cylinder `(0,T) × 𝕋ᵈ` and `∫ f φ ≥ 0` for every `C¹` periodic test
`φ ≥ 0` vanishing at both time faces, then `f ≥ 0` almost everywhere. The torus version
(smooth periodic tests, no time variable) is in `AnalysisBase.Lp.TestPositivityTorus`, and the
general step from a nonnegative signed measure in `AnalysisBase.Lp.WithDensityNonneg`; both are
imported here, so every declaration of the namespace `AnalysisBase.Lp.TestPositivity` is reachable
from this module.

* `AnalysisBase.Lp.TestPositivity.ae_nonneg_of_cylinder_tests`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.BoundedVariation
open scoped ENNReal Topology BoundedContinuousFunction

namespace AnalysisBase.Lp.TestPositivity

noncomputable section

/-- **Cylinder version.** If `f` is integrable on the cylinder and `∫ f φ ≥ 0` for every `C¹`
periodic test `φ ≥ 0` vanishing at both time faces, then `f ≥ 0` a.e. -/
theorem ae_nonneg_of_cylinder_tests {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (h : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (∀ z, 0 ≤ φ.toCylinder z) →
      0 ≤ ∫ z, f z * φ.toCylinder z ∂cylinderMeasure d T) :
    ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z := by
  have hsupp : ((cylinderMeasure d T).withDensityᵥ f).variation (openCylinder d T)ᶜ = 0 := by
    rw [Measure.variation_withDensityᵥ hf]
    have hm : MeasurableSet (openCylinder d T)ᶜ :=
      (measurableSet_Ioo.prod MeasurableSet.univ).compl
    rw [withDensity_apply _ hm,
      Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
    simp
  refine ae_nonneg_of_withDensityᵥ_nonneg hf ?_
  refine AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg hT _ hsupp
    fun φ hφ hφ0 => ?_
  obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
  rw [integral_withDensityᵥ_bounded hf (φ.toCylinder_memLp_top T).aestronglyMeasurable hC]
  have := h φ hφ hφ0
  simpa [mul_comm] using this

end

end AnalysisBase.Lp.TestPositivity
