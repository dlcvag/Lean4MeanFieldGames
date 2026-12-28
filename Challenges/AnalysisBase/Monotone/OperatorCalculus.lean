/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: calculus of monotone, hemicontinuous and coercive operators
-/

open Filter Set

namespace AnalysisBase.Monotone

/-- Restricting the domain preserves monotonicity. -/
theorem IsMonotoneOperator.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D D' : Set X} {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator D A) (h : D' ⊆ D) : IsMonotoneOperator D' A := by
  sorry

/-- The sum of two monotone operators is monotone. -/
theorem IsMonotoneOperator.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator D A) (hB : IsMonotoneOperator D B) :
    IsMonotoneOperator D (A + B) := by
  sorry

/-- Multiplication by a nonnegative scalar preserves monotonicity. -/
theorem IsMonotoneOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsMonotoneOperator D A) : IsMonotoneOperator D (c • A) := by
  sorry

/-- Restricting the endpoints of the tested segments preserves hemicontinuity. -/
theorem IsHemicontinuousOperator.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D D' : Set X} {A : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator D A) (h : D' ⊆ D) : IsHemicontinuousOperator D' A := by
  sorry

/-- The sum of two hemicontinuous operators is hemicontinuous. -/
theorem IsHemicontinuousOperator.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator D A) (hB : IsHemicontinuousOperator D B) :
    IsHemicontinuousOperator D (A + B) := by
  sorry

/-- Multiplication by any real scalar preserves hemicontinuity. -/
theorem IsHemicontinuousOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} (c : ℝ)
    (hA : IsHemicontinuousOperator D A) : IsHemicontinuousOperator D (c • A) := by
  sorry

/-- A norm-continuous operator on the convex hull of the domain is hemicontinuous. -/
theorem isHemicontinuousOperator_of_continuousOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} (hA : ContinuousOn A (convexHull ℝ D)) :
    IsHemicontinuousOperator D A := by
  sorry

/-- Adding a monotone operator preserves coercivity, using the same base point. -/
theorem IsCoerciveOperator.add_monotone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsCoerciveOperator D A) (hB : IsMonotoneOperator D B) :
    IsCoerciveOperator D (A + B) := by
  sorry

/-- Multiplication by a positive scalar preserves coercivity. -/
theorem IsCoerciveOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ}
    (hc : 0 < c) (hA : IsCoerciveOperator D A) : IsCoerciveOperator D (c • A) := by
  sorry

/-- On a nonempty bounded set every operator is coercive. -/
theorem isCoerciveOperator_of_isBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X}
    (hD : Bornology.IsBounded D) (hne : D.Nonempty) : IsCoerciveOperator D A := by
  sorry

/-- A monotone operator plus a positive multiple of a coercive operator is coercive. -/
theorem IsMonotoneOperator.add_smul_coercive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X} {ε : ℝ}
    (hε : 0 < ε) (hA : IsMonotoneOperator D A) (hB : IsCoerciveOperator D B) :
    IsCoerciveOperator D (A + ε • B) := by
  sorry

/-- A positive monotone, hemicontinuous, coercive perturbation of a monotone hemicontinuous
operator admits a strong variational inequality solution on a closed convex set in a reflexive
space. -/
theorem exists_strong_vi_regularized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε)
    (hA_mono : IsMonotoneOperator K A) (hA_hemi : IsHemicontinuousOperator K A)
    (hB_mono : IsMonotoneOperator K B) (hB_coer : IsCoerciveOperator K B)
    (hB_hemi : IsHemicontinuousOperator K B) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • B) u (v - u) := by
  sorry

end AnalysisBase.Monotone
