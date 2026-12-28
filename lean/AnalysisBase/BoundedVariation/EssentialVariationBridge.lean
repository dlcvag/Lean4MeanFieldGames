/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.Approximate
import AnalysisBase.BoundedVariation.EssentialVariation

/-!
# `ApproxContinuousAtReal` is `Lp.ApproxContinuousAt` in dimension one

`AnalysisBase.BoundedVariation.ApproxContinuousAtReal` is the one-variable form of
`AnalysisBase.Lp.ApproxContinuousAt` (which lives on `EuclideanSpace ℝ (Fin n)`). The two are
equivalent through the measure-preserving isometry `ℝ ≃ EuclideanSpace ℝ (Fin 1)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The measurable equivalence `ℝ ≃ EuclideanSpace ℝ (Fin 1)`, `s ↦ (s)`. -/
def lineEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

theorem lineEquiv_apply (s : ℝ) (i : Fin 1) : lineEquiv s i = s := by
  simp [lineEquiv]

theorem lineEquiv_measurePreserving : MeasurePreserving lineEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).symm.trans
    (PiLp.volume_preserving_toLp (Fin 1))

theorem norm_lineEquiv_sub (s t : ℝ) : ‖lineEquiv s - lineEquiv t‖ = |s - t| := by
  rw [EuclideanSpace.norm_eq]
  simp [lineEquiv_apply, Real.sqrt_sq_eq_abs]

/-- The function `ℝ → ℝ` seen as a function `E 1 → E 1`. -/
def liftFun (f : ℝ → ℝ) : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun y => lineEquiv (f (lineEquiv.symm y))

/-- **Bridge:** `ApproxContinuousAtReal` is `Lp.ApproxContinuousAt` in dimension one. -/
theorem approxContinuousAtReal_iff (f : ℝ → ℝ) (t : ℝ) :
    ApproxContinuousAtReal f t ↔ AnalysisBase.Lp.ApproxContinuousAt (liftFun f) (lineEquiv t) := by
  have key : ∀ (ε r : ℝ), volume (closedBall (lineEquiv t) r ∩
      {y | ε ≤ ‖liftFun f y - lineEquiv (f t)‖}) =
      volume (closedBall t r ∩ {y | ε ≤ |f y - f t|}) := by
    intro ε r
    rw [← lineEquiv_measurePreserving.measure_preimage_equiv]
    congr 1
    ext s
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, liftFun,
      MeasurableEquiv.symm_apply_apply, dist_eq_norm, norm_lineEquiv_sub, Real.norm_eq_abs]
  have key2 : ∀ r : ℝ, volume (closedBall (lineEquiv t) r) = volume (closedBall t r) := by
    intro r
    rw [← lineEquiv_measurePreserving.measure_preimage_equiv]
    congr 1
    ext s
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, norm_lineEquiv_sub, Real.norm_eq_abs]
  unfold ApproxContinuousAtReal AnalysisBase.Lp.ApproxContinuousAt
    AnalysisBase.Lp.HasApproxLimit
  have hft : liftFun f (lineEquiv t) = lineEquiv (f t) := by
    simp [liftFun]
  simp only [hft, key2, key]

end

end AnalysisBase.BoundedVariation
