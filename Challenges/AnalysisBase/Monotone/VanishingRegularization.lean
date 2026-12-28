/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: vanishing regularization for monotone variational inequalities
-/

open Filter Set
open scoped Topology

namespace AnalysisBase.Monotone

/-- **Strong implies weak variational inequality.** If `A` is monotone on `K` and `u ∈ K` solves
the strong variational inequality on `K`, then `u` solves the weak variational inequality on `K`. -/
theorem weak_vi_of_strong_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) {u : X} (hu : u ∈ K)
    (hstrong : ∀ v ∈ K, 0 ≤ A u (v - u)) :
    ∀ v ∈ K, 0 ≤ A v (v - u) := by
  sorry

/-- Nonnegative perturbation of a monotone operator by another monotone operator is monotone. -/
theorem IsMonotoneOperator.add_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneOperator K (A + c • B) := by
  sorry

/-- **Limit of regularized weak variational inequalities.** If each `u n` solves the weak
variational inequality against tests in `D` for `A + ε n • B`, `ε n → 0`, and `u n` converges
weakly to `u₀`, then `u₀` solves the weak variational inequality against tests in `D` for `A`.
Neither monotonicity of `A, B` nor membership `u n ∈ D` is needed. -/
theorem weak_vi_of_regularized_weak_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → X} {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ D, 0 ≤ (A + ε n • B) v (v - u n)) :
    ∀ v ∈ D, 0 ≤ A v (v - u₀) := by
  sorry

/-- **Limit of regularized weak variational inequalities with a separate test set.** If `u n ∈ K`
for a closed convex set `K`, `u n` converges weakly to `u₀`, `ε n → 0`, and each `u n` satisfies
the weak variational inequality for `A + ε n • B` against tests in a set `D`, then `u₀ ∈ K` and
`u₀` satisfies the weak variational inequality for `A` against tests in `D`. -/
theorem weak_vi_on_testSet_of_regularized_weak_vi
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K D : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) {A B : X → StrongDual ℝ X}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → X} (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ D, 0 ≤ (A + ε n • B) v (v - u n)) :
    u₀ ∈ K ∧ ∀ v ∈ D, 0 ≤ A v (v - u₀) := by
  sorry

/-- **Limit of regularized strong variational inequalities.** If `A` and `B` are monotone on `K`,
`0 ≤ ε n`, `ε n → 0`, each `u n ∈ K` solves the strong variational inequality on `K` for
`A + ε n • B`, and `u n` converges weakly to `u₀`, then `u₀` solves the weak variational inequality
on `K` for `A`. -/
theorem weak_vi_of_regularized_strong_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n)) :
    ∀ v ∈ K, 0 ≤ A v (v - u₀) := by
  sorry

/-- **Existence of a weak variational inequality solution from an a priori bound on regularized
solutions.** In a reflexive space `X`, if `K` is closed and convex, `A` and `B` are monotone on `K`,
`0 < ε n`, `ε n → 0`, each `u n ∈ K` solves the strong variational inequality on `K` for
`A + ε n • B`, and `‖u n‖ ≤ C` for all `n`, then there exist `u₀ ∈ K` and a strictly increasing
subsequence `φ` such that `u (φ n)` converges weakly to `u₀` and `u₀` solves the weak variational
inequality on `K` for `A`. -/
theorem exists_weak_vi_of_regularized_strong_vi
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n))
    {C : ℝ} (hbound : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : X) (φ : ℕ → ℕ), u₀ ∈ K ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f u₀))) ∧
      ∀ v ∈ K, 0 ≤ A v (v - u₀) := by
  sorry

/-- **Existence of a strong variational inequality solution from an a priori bound on regularized
solutions.** Under the hypotheses of `exists_weak_vi_of_regularized_strong_vi`, if `A` is also
hemicontinuous on `K`, then the weak limit `u₀ ∈ K` solves the strong variational inequality on `K`
for `A`. -/
theorem exists_strong_vi_of_regularized_strong_vi
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    (hA_hemi : IsHemicontinuousOperator K A)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n))
    {C : ℝ} (hbound : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : X) (φ : ℕ → ℕ), u₀ ∈ K ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f u₀))) ∧
      ∀ v ∈ K, 0 ≤ A u₀ (v - u₀) := by
  sorry

end AnalysisBase.Monotone
