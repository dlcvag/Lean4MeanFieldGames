/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# The unit cell of the torus and minima of functions on Euclidean space

The half-open unit cell has volume one, every point has an integer translate in the closed cell,
and partial derivatives vanish at a global minimum. Periodic maximum principles use the last two
together: a periodic continuous function attains its minimum on the closed cell.

## Main declarations

* `AnalysisBase.Domains.volume_euclideanCell`
* `AnalysisBase.Domains.exists_periodic_shift_mem_closedCell`
* `AnalysisBase.Domains.partialDeriv_eq_zero_of_forall_le`
-/

open MeasureTheory Set

namespace AnalysisBase.Domains

/-- The half-open unit cell has volume one. -/
theorem volume_euclideanCell (d : ℕ) : volume (euclideanCell d) = 1 := by
  have h1 : volume (euclideanCell d) = (volume.restrict (euclideanCell d)) Set.univ := by
    rw [Measure.restrict_apply_univ]
  have hpre : torusQuotient d ⁻¹' Set.univ = Set.univ := rfl
  rw [h1, ← hpre, (torusQuotient_measurePreserving d).measure_preimage
    MeasurableSet.univ.nullMeasurableSet]
  have hpre2 : cellEquiv d ⁻¹' Set.univ = Set.univ := rfl
  rw [← hpre2, (cellEquiv_measurePreserving d).measure_preimage
    MeasurableSet.univ.nullMeasurableSet]
  exact cellMeasure_univ d

/-- Every point has an integer translate in the closed unit cell. -/
theorem exists_periodic_shift_mem_closedCell {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ,
      (x + WithLp.toLp 2 (fun i => (k i : ℝ))) ∈
        {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
  refine ⟨fun i => -⌊x i⌋, fun i => ?_⟩
  simp only [PiLp.add_apply, Int.cast_neg, Set.mem_Icc]
  exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩

/-- The partial derivatives of a function vanish at a global minimum. -/
theorem partialDeriv_eq_zero_of_forall_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ y, g x₀ ≤ g y) (i : Fin d) :
    partialDeriv i g x₀ = 0 := by
  have hloc : IsLocalMin g x₀ := Filter.Eventually.of_forall hmin
  unfold partialDeriv
  rw [hloc.fderiv_eq_zero]
  simp

end AnalysisBase.Domains
