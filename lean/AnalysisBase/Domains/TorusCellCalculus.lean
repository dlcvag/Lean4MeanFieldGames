/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# Spatial calculus on the periodic cell

Small facts about the Euclidean unit cell that periodic-calculus proofs use repeatedly:
compactness of the closed cell, measurability of the half-open cell, its unit volume, and
`C¹` regularity of a partial derivative of a `C²` function. They are collected here so that
no consumer needs a private copy.

The names live in `AnalysisBase.Domains.CellCalculus` and are not exported by
`open AnalysisBase.Domains`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace AnalysisBase.Domains.CellCalculus

/-- The closed unit cell of `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_closedCell (d : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hcomp : IsCompact (Set.pi univ fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} =
      e '' (Set.pi univ fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_true_left]
    constructor
    · intro hx
      exact ⟨e.symm x, fun i => hx i, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
  rw [heq]
  exact hcomp.image e.continuous

/-- The half-open unit cell is measurable. -/
theorem measurableSet_euclideanCell (d : ℕ) : MeasurableSet (euclideanCell d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d =>
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- The half-open unit cell has volume one for the normalized integral. -/
theorem integral_one_euclideanCell (d : ℕ) :
    (∫ _x in euclideanCell d, (1 : ℝ)) = 1 := by
  have h := (integral_lift d (fun _ => (1 : ℝ))).symm
  simpa [torusMeasure] using h

/-- A partial derivative of a `C²` function is `C¹`. -/
theorem contDiff_one_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin d) : ContDiff ℝ 1 (partialDeriv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (by norm_num))

end AnalysisBase.Domains.CellCalculus
