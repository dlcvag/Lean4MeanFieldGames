/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Compact operators: limits of finite-rank operators, and Riesz's theorem

Real normed spaces, following Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011):

* `isCompact_closure_image_closedBall_of_tendsto_finiteRank`: Corollary 6.2 (p. 157), a norm
  limit of finite-rank operators is compact.
* `isCompact_closedBall_iff_finiteDimensional`: Theorem 6.5 (p. 160), Riesz.

An operator `T` is compact, in Brezis's sense, when `T(B_E)` has compact closure in `F`, with
`B_E` the closed unit ball. Corollary 6.2 is stated in that form and proved through Mathlib's
`IsCompactOperator` and `isCompactOperator_of_tendsto`.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- A finite-rank continuous linear map between real normed spaces is a compact operator
(Mathlib's `IsCompactOperator`): it factors through its finite-dimensional, hence proper,
range. -/
theorem isCompactOperator_of_finiteDimensional_range
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : FiniteDimensional ℝ (LinearMap.range (T : E →ₗ[ℝ] F))) :
    IsCompactOperator T := by
  have hrng : ∀ x, T x ∈ LinearMap.range (T : E →ₗ[ℝ] F) := fun x => ⟨x, rfl⟩
  let S : E →L[ℝ] LinearMap.range (T : E →ₗ[ℝ] F) := T.codRestrict _ hrng
  have hS : IsCompactOperator S :=
    isCompactOperator_of_locallyCompactSpace_dom S
  have h2 := hS.clm_comp (LinearMap.range (T : E →ₗ[ℝ] F)).subtypeL
  exact h2

/-- Brezis, Corollary 6.2 (p. 157): let `E` be a normed space and `F` a Banach space, and
let `Tₙ : E → F` be bounded operators of finite rank (`dim R(Tₙ) < ∞`) converging to `T` in
operator norm. Then `T` is compact: the closure of `T(B_E)` is compact, `B_E` the closed unit
ball. The book also takes `E` complete, which is not needed. Rests on Mathlib's
`isCompactOperator_of_tendsto`. -/
theorem isCompact_closure_image_closedBall_of_tendsto_finiteRank
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Tn : ℕ → E →L[ℝ] F) (T : E →L[ℝ] F)
    (hfin : ∀ n, FiniteDimensional ℝ (LinearMap.range (Tn n : E →ₗ[ℝ] F)))
    (hlim : Tendsto (fun n => ‖Tn n - T‖) atTop (𝓝 0)) :
    IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) := by
  have hconv : Tendsto Tn atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hlim
  have hc : IsCompactOperator T :=
    isCompactOperator_of_tendsto hconv
      (Eventually.of_forall fun n => isCompactOperator_of_finiteDimensional_range _ (hfin n))
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℝ] F) one_pos).mp hc

/-- Brezis, Theorem 6.5 (p. 160), Riesz: the closed unit ball of a real normed space `E` is
compact if and only if `E` is finite-dimensional. The forward direction is Mathlib's
`FiniteDimensional.of_isCompact_closedBall₀`; the converse uses properness of finite-dimensional
real normed spaces. -/
theorem isCompact_closedBall_iff_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCompact (Metric.closedBall (0 : E) 1) ↔ FiniteDimensional ℝ E := by
  constructor
  · intro h
    exact FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos h
  · intro h
    exact isCompact_closedBall _ _

end AnalysisBase.FunctionalAnalysis
