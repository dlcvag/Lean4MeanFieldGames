/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: variational inequalities for monotone operators
-/

namespace AnalysisBase.Monotone

/-- **Debrunner–Flor on a polytope.** A monotone operator on the convex hull of a finite nonempty
set has a solution of the weak variational inequality there. -/
theorem exists_weak_vi_convexHull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Finset X} (hF : F.Nonempty) {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator (convexHull ℝ (F : Set X)) A) :
    ∃ u ∈ convexHull ℝ (F : Set X), ∀ v ∈ convexHull ℝ (F : Set X), 0 ≤ A v (v - u) := by
  sorry

/-- **Weak variational inequality.** On a reflexive space, a monotone coercive operator on a convex
set `K` has a solution of the weak variational inequality in the closure of `K`. -/
theorem exists_weak_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator K A) (hcoer : IsCoerciveOperator K A) :
    ∃ u ∈ closure K, ∀ v ∈ K, 0 ≤ A v (v - u) := by
  sorry

/-- **Minty's lemma.** For a hemicontinuous operator on a convex set, a solution in the set of the
weak variational inequality also solves the strong one. -/
theorem strong_vi_of_weak_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator K A) {u : X} (hu : u ∈ K)
    (hweak : ∀ v ∈ K, 0 ≤ A v (v - u)) :
    ∀ v ∈ K, 0 ≤ A u (v - u) := by
  sorry

/-- **Strong variational inequality.** On a reflexive space, a monotone, coercive, hemicontinuous
operator on a closed convex set `K` has a solution of the strong variational inequality in `K`. -/
theorem exists_strong_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator K A) (hcoer : IsCoerciveOperator K A)
    (hhemi : IsHemicontinuousOperator K A) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ A u (v - u) := by
  sorry

end AnalysisBase.Monotone
