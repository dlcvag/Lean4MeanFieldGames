/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.VectorRiesz
import Papers.AshrafyanGomes2026.PlaneBridge
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Riesz representation of bounded functionals by vector measures on the plane

A bounded linear functional `L` on the bounded continuous fields `ℝ × ℝ →ᵇ Plane` with
`‖L‖ ≤ C` is represented on compactly supported fields by a finite vector measure `D` of total
variation at most `C`: `(∫ᵛ φ ∂•D) i = L (φ • eᵢ)`.

This is the library's `AnalysisBase.FunctionalAnalysis.vector_riesz_representation`, stated on the
Euclidean plane, carried to `ℝ × ℝ` by the linear homeomorphism `toPlane`.
-/

noncomputable section

namespace CrowdCollision

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

/-- **Vector Riesz representation.** A bounded functional `L` on the bounded continuous fields of
the plane with `‖L‖ ≤ C` is represented, on compactly supported fields, by a vector measure of
total variation at most `C`. -/
theorem vector_riesz_plane (L : ((ℝ × ℝ) →ᵇ Plane) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ‖L‖ ≤ C) :
    ∃ D : VectorMeasure (ℝ × ℝ) Plane, D.variation univ ≤ ENNReal.ofReal C ∧
      ∀ (φ : (ℝ × ℝ) →ᵇ ℝ) (f : (ℝ × ℝ) →ᵇ Plane) (i : Fin 2),
        HasCompactSupport f → (∀ x, f x = φ x • EuclideanSpace.single i 1) →
          (∫ᵛ x, φ x ∂•D) i = L f := by
  let e := Coerc.toPlaneCE
  let g : C(ℝ × ℝ, Plane) := ⟨e, e.continuous⟩
  let g' : C(Plane, ℝ × ℝ) := ⟨e.symm, e.symm.continuous⟩
  let pull : (Plane →ᵇ Plane) →ₗ[ℝ] ((ℝ × ℝ) →ᵇ Plane) :=
    { toFun := fun f => f.compContinuous g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull : ∀ f, ‖pull f‖ ≤ ‖f‖ := fun f =>
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x => f.norm_coe_le_norm (g x)
  let L' : (Plane →ᵇ Plane) →L[ℝ] ℝ := LinearMap.mkContinuous (L.toLinearMap ∘ₗ pull) C fun f =>
    (L.le_opNorm (pull f)).trans (mul_le_mul hL (hpull f) (norm_nonneg _) hC)
  obtain ⟨D, hD, hrep⟩ := AnalysisBase.FunctionalAnalysis.vector_riesz_representation L' hC
    (LinearMap.mkContinuous_norm_le _ hC _)
  let m : Plane ≃ᵐ ℝ × ℝ := e.symm.toHomeomorph.toMeasurableEquiv
  refine ⟨D.map m, ?_, fun φ f i hfc hfi => ?_⟩
  · calc
      (D.map m).variation univ ≤ (D.variation.map m) univ :=
        VectorMeasure.variation_map_le univ
      _ = D.variation univ := by simp [Measure.map_apply m.measurable MeasurableSet.univ]
      _ ≤ ENNReal.ofReal C := hD
  · rw [VectorMeasure.integral_map_equiv m φ]
    refine (hrep (φ.compContinuous g') (f.compContinuous g') i
      (hfc.comp_homeomorph e.symm.toHomeomorph) fun x => hfi _).trans ?_
    exact congrArg L (BoundedContinuousFunction.ext fun x => congrArg f (e.symm_apply_apply x))

end CrowdCollision
