/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.CoerciveCriteria
import AnalysisBase.Monotone.OperatorCalculus

/-!
# Pullbacks and finite sums of monotone operators

The pullback of a dual-valued operator along a continuous linear map preserves monotonicity
and hemicontinuity on the inverse image of its domain. Finite sums preserve both properties.
These operations assemble regularizing operators from their scalar or coordinate components.
-/

open Filter

namespace AnalysisBase.Monotone

/-- Pullback along a continuous linear map preserves monotonicity. -/
theorem IsMonotoneOperator.pullback
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Set Y} {A : Y → StrongDual ℝ Y}
    (hA : IsMonotoneOperator D A) (T : X →L[ℝ] Y) :
    IsMonotoneOperator (T ⁻¹' D) (fun x => (A (T x)).comp T) := by
  intro u hu v hv
  simpa only [sub_apply, ContinuousLinearMap.comp_apply, map_sub] using
    hA hu hv

/-- Pullback along a continuous linear map preserves hemicontinuity. -/
theorem IsHemicontinuousOperator.pullback
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Set Y} {A : Y → StrongDual ℝ Y}
    (hA : IsHemicontinuousOperator D A) (T : X →L[ℝ] Y) :
    IsHemicontinuousOperator (T ⁻¹' D) (fun x => (A (T x)).comp T) := by
  intro u hu v hv w
  simpa only [ContinuousLinearMap.comp_apply, map_add, map_smul] using hA hu hv (T w)

/-- A finite sum of monotone operators is monotone. -/
theorem IsMonotoneOperator.sum
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : ι → X → StrongDual ℝ X} (s : Finset ι)
    (hA : ∀ i ∈ s, IsMonotoneOperator D (A i)) :
    IsMonotoneOperator D (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro u hu v hv
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- A finite sum of hemicontinuous operators is hemicontinuous. -/
theorem IsHemicontinuousOperator.sum
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : ι → X → StrongDual ℝ X} (s : Finset ι)
    (hA : ∀ i ∈ s, IsHemicontinuousOperator D (A i)) :
    IsHemicontinuousOperator D (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro u hu v hv w
      simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- An eventual superlinear radial lower bound at each base point gives coercivity on any
nonempty set; derived from the single-base-point criterion
`AnalysisBase.Monotone.isCoerciveOperator_of_single_power_lower_bound`. -/
theorem isCoerciveOperator_of_power_lower_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hne : K.Nonempty) {A : X → StrongDual ℝ X} {p : ℝ} (hp : 1 < p)
    (hbound : ∀ w ∈ K, ∃ C D R : ℝ, ∀ v ∈ K, R ≤ ‖v‖ →
      (‖v‖ ^ (p - 1) - C) * (‖v‖ - D) ≤ (A v - A w) (v - w)) :
    IsCoerciveOperator K A := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨C, D, R, hbound⟩ := hbound w hw
  exact isCoerciveOperator_of_single_power_lower_bound hw hp hbound

end AnalysisBase.Monotone
