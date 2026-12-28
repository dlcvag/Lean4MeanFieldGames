/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FixedPoints.Schauder

/-!
# Zeros of a Vector Field on a Closed Ball

This file formalizes the Lemma ("Zeros of a vector field") of Section 9.1 (printed p. 529) of
Lawrence C. Evans, *Partial Differential Equations*, 2nd edition: a continuous vector field `v` on
a finite-dimensional real inner product space (and in particular on `EuclideanSpace ℝ (Fin n)`)
satisfying `⟪v x, x⟫_ℝ ≥ 0` on the sphere `{x | ‖x‖ = r}` (`r > 0`) vanishes at some point of the
closed ball `Metric.closedBall 0 r`.

The proof follows Evans directly, applying `AnalysisBase.FixedPoints.schauder_fixed_point`
(Brouwer's fixed point theorem on the compact convex closed ball `Metric.closedBall 0 r`) to
`w x = -(r / ‖v x‖) • v x`.

## Main results

* `AnalysisBase.FixedPoints.exists_zero_closedBall_of_inner_nonneg`: general finite-dimensional
  real inner product space version (assuming continuity only on `Metric.closedBall 0 r`).
* `AnalysisBase.FixedPoints.exists_zero_closedBall_euclidean_of_inner_nonneg`: specialization to
  `EuclideanSpace ℝ (Fin n)` with `Continuous v`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Metric Set

namespace AnalysisBase.FixedPoints

/-- **Zeros of a vector field** (finite-dimensional inner product space version; Evans,
*Partial Differential Equations*, 2nd ed., Section 9.1, Lemma, printed p. 529):
If `E` is a finite-dimensional real inner product space, `r > 0`, and `v : E → E` is continuous on
`Metric.closedBall 0 r` with `0 ≤ ⟪v x, x⟫_ℝ` whenever `‖x‖ = r`, then `v` has a zero in
`Metric.closedBall 0 r`.

Note: Evans denotes the closed ball `{x | ‖x‖ ≤ r}` by `B(0, r)` (reserving `B⁰(0, r)` for the
open ball). -/
theorem exists_zero_closedBall_of_inner_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) {v : E → E}
    (hv_cont : ContinuousOn v (Metric.closedBall (0 : E) r))
    (hv_bdry : ∀ x : E, ‖x‖ = r → 0 ≤ inner ℝ (v x) x) :
    ∃ x ∈ Metric.closedBall (0 : E) r, v x = 0 := by
  by_contra hno
  push Not at hno
  have hnorm_pos : ∀ x ∈ Metric.closedBall (0 : E) r, 0 < ‖v x‖ := fun x hx =>
    norm_pos_iff.mpr (hno x hx)
  let w : E → E := fun x => (-(r / ‖v x‖)) • v x
  have hw_cont : ContinuousOn w (Metric.closedBall (0 : E) r) :=
    (continuousOn_const.div hv_cont.norm (fun x hx => (hnorm_pos x hx).ne')).neg.smul hv_cont
  have hw_norm : ∀ x ∈ Metric.closedBall (0 : E) r, ‖w x‖ = r := by
    intro x hx
    have hpos : 0 < ‖v x‖ := hnorm_pos x hx
    simp only [w, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hr hpos)]
    exact div_mul_cancel₀ r hpos.ne'
  have hw_maps : MapsTo w (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) := by
    intro x hx
    rw [mem_closedBall_zero_iff, hw_norm x hx]
  have hne : (Metric.closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨z, hz_mem, hz_fix⟩ :=
    schauder_fixed_point hne (isCompact_closedBall (0 : E) r) (convex_closedBall (0 : E) r)
      hw_cont hw_maps
  have hz_norm : ‖z‖ = r := by rw [← hz_fix, hw_norm z hz_mem]
  have hbdry : 0 ≤ inner ℝ (v z) z := hv_bdry z hz_norm
  have hsq : r ^ 2 = -(r / ‖v z‖) * inner ℝ (v z) z := by
    calc r ^ 2 = ‖z‖ ^ 2 := by rw [hz_norm]
      _ = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
      _ = inner ℝ (w z) z := by rw [hz_fix]
      _ = -(r / ‖v z‖) * inner ℝ (v z) z := by
        simp only [w, inner_smul_left, conj_trivial]
  have hrhs_le : -(r / ‖v z‖) * inner ℝ (v z) z ≤ 0 := by
    have hcoeff : 0 ≤ r / ‖v z‖ := div_nonneg hr.le (hnorm_pos z hz_mem).le
    nlinarith
  nlinarith [sq_pos_of_pos hr]

/-- **Zeros of a vector field** (Evans, *Partial Differential Equations*, 2nd ed., Section 9.1,
Lemma, printed p. 529):
A continuous vector field `v : ℝⁿ → ℝⁿ` satisfying `0 ≤ ⟪v x, x⟫_ℝ` whenever `‖x‖ = r` for some
`r > 0` vanishes at some point of the closed ball `Metric.closedBall 0 r`. -/
theorem exists_zero_closedBall_euclidean_of_inner_nonneg
    {n : ℕ} {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_cont : Continuous v)
    (hv_bdry : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r → 0 ≤ inner ℝ (v x) x) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, v x = 0 :=
  exists_zero_closedBall_of_inner_nonneg hr hv_cont.continuousOn hv_bdry

end AnalysisBase.FixedPoints
