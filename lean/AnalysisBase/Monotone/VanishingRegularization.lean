/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic
import AnalysisBase.Monotone.VariationalInequality
import AnalysisBase.Monotone.OperatorCalculus
import AnalysisBase.FunctionalAnalysis.WeakConvergence
import AnalysisBase.FunctionalAnalysis.WeakClosure
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Vanishing regularization for monotone variational inequalities

When a monotone operator `A : X → StrongDual ℝ X` is not coercive on `K`, one regularizes it by
`A + ε n • B` with a coercive monotone operator `B` and passes to the weak limit as `ε n → 0`.
This module proves the abstract limit and compactness steps for vanishing regularization:

* `AnalysisBase.Monotone.weak_vi_of_strong_vi`: for an operator monotone on `K`, any solution in
  `K` of the strong variational inequality solves the weak variational inequality on `K`.
* `AnalysisBase.Monotone.IsMonotoneOperator.add_smul`: if `A` and `B` are monotone on `K` and
  `0 ≤ c`, then `A + c • B` is monotone on `K`.
* `AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi`: if `u n` converges weakly to `u₀`,
  `ε n → 0`, and each `u n` satisfies the weak variational inequality for `A + ε n • B` against
  tests in a set `D`, then `u₀` satisfies the weak variational inequality for `A` against tests in
  `D` (without any monotonicity assumption or membership constraint `u n ∈ D`).
* `AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi`: two-set version recording
  weak closure membership `u₀ ∈ K` when `u n ∈ K` for a closed convex set `K` and tests are taken
  in a second test set `D`.
* `AnalysisBase.Monotone.weak_vi_of_regularized_strong_vi`: if `A` and `B` are monotone on `K`,
  `0 ≤ ε n`, `ε n → 0`, each `u n ∈ K` solves the strong variational inequality on `K` for
  `A + ε n • B`, and `u n` converges weakly to `u₀`, then `u₀` solves the weak variational
  inequality on `K` for `A`.
* `AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi` and
  `AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi`: existence of a weakly
  convergent subsequence and a weak (or strong, when `A` is hemicontinuous) variational inequality
  solution in `K` from a uniformly norm-bounded sequence of regularized strong solutions in a
  reflexive real normed space.
-/

open Filter Set
open scoped Topology

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Strong implies weak variational inequality.** If `A` is monotone on `K` and `u ∈ K` solves
the strong variational inequality on `K`, then `u` solves the weak variational inequality on `K`. -/
theorem weak_vi_of_strong_vi {K : Set X} {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) {u : X} (hu : u ∈ K)
    (hstrong : ∀ v ∈ K, 0 ≤ A u (v - u)) :
    ∀ v ∈ K, 0 ≤ A v (v - u) := by
  intro v hv
  have hmono : 0 ≤ (A v - A u) (v - u) := hA hv hu
  have hst : 0 ≤ A u (v - u) := hstrong v hv
  simp only [sub_apply] at hmono
  linarith

/-- Nonnegative perturbation of a monotone operator by another monotone operator is monotone. -/
theorem IsMonotoneOperator.add_smul {K : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneOperator K (A + c • B) :=
  hA.add (hB.smul hc)

/-- **Limit of regularized weak variational inequalities.** If each `u n` solves the weak
variational inequality against tests in `D` for `A + ε n • B`, `ε n → 0`, and `u n` converges
weakly to `u₀`, then `u₀` solves the weak variational inequality against tests in `D` for `A`.
Neither monotonicity of `A, B` nor membership `u n ∈ D` is needed. -/
theorem weak_vi_of_regularized_weak_vi {D : Set X} {A B : X → StrongDual ℝ X}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → X} {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ D, 0 ≤ (A + ε n • B) v (v - u n)) :
    ∀ v ∈ D, 0 ≤ A v (v - u₀) := by
  intro v hv
  have hA_lim : Tendsto (fun n => A v (v - u n)) atTop (𝓝 (A v (v - u₀))) := by
    have h1 : Tendsto (fun n => A v v - A v (u n)) atTop (𝓝 (A v v - A v u₀)) :=
      tendsto_const_nhds.sub (hweak (A v))
    simpa only [map_sub] using h1
  have hB_lim : Tendsto (fun n => B v (v - u n)) atTop (𝓝 (B v (v - u₀))) := by
    have h1 : Tendsto (fun n => B v v - B v (u n)) atTop (𝓝 (B v v - B v u₀)) :=
      tendsto_const_nhds.sub (hweak (B v))
    simpa only [map_sub] using h1
  have hεB_lim : Tendsto (fun n => ε n * B v (v - u n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε.mul hB_lim
  have hsum_lim :
      Tendsto (fun n => (A + ε n • B) v (v - u n)) atTop (𝓝 (A v (v - u₀))) := by
    have h := hA_lim.add hεB_lim
    simpa only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, add_zero] using h
  exact ge_of_tendsto hsum_lim (Eventually.of_forall fun n => hvi n v hv)

/-- A weakly convergent sequence in a closed convex set `K` has its weak limit in `K`. -/
private lemma mem_of_weakly_tendsto_isClosed_convex {K : Set X}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) {u : ℕ → X} (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))) :
    u₀ ∈ K := by
  obtain ⟨y, hy_mem, hy_tendsto⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto hweak
  refine hK_closed.mem_of_tendsto hy_tendsto (Eventually.of_forall fun n => ?_)
  have hsub : u '' Set.Ici n ⊆ K := by
    rintro _ ⟨k, -, rfl⟩
    exact hu k
  exact convexHull_min hsub hK (hy_mem n)

/-- **Limit of regularized weak variational inequalities with a separate test set.** If `u n ∈ K`
for a closed convex set `K`, `u n` converges weakly to `u₀`, `ε n → 0`, and each `u n` satisfies
the weak variational inequality for `A + ε n • B` against tests in a set `D`, then `u₀ ∈ K` and
`u₀` satisfies the weak variational inequality for `A` against tests in `D`. -/
theorem weak_vi_on_testSet_of_regularized_weak_vi {K D : Set X}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) {A B : X → StrongDual ℝ X}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → X} (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ D, 0 ≤ (A + ε n • B) v (v - u n)) :
    u₀ ∈ K ∧ ∀ v ∈ D, 0 ≤ A v (v - u₀) :=
  ⟨mem_of_weakly_tendsto_isClosed_convex hK hK_closed hu hweak,
    weak_vi_of_regularized_weak_vi hε hweak hvi⟩

/-- **Limit of regularized strong variational inequalities.** If `A` and `B` are monotone on `K`,
`0 ≤ ε n`, `ε n → 0`, each `u n ∈ K` solves the strong variational inequality on `K` for
`A + ε n • B`, and `u n` converges weakly to `u₀`, then `u₀` solves the weak variational inequality
on `K` for `A`. -/
theorem weak_vi_of_regularized_strong_vi {K : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n)) :
    ∀ v ∈ K, 0 ≤ A v (v - u₀) :=
  weak_vi_of_regularized_weak_vi hε hweak fun n =>
    weak_vi_of_strong_vi (hA.add_smul hB (hε_nonneg n)) (hu n) (hvi n)

/-- **Existence of a weak variational inequality solution from a bounded range.** In a reflexive
space `X`, if `K` is closed and convex, `A` and `B` are monotone on `K`, `0 ≤ ε n`, `ε n → 0`,
each `u n ∈ K` solves the strong variational inequality on `K` for `A + ε n • B`, and the range of
`u` is bounded, then there exist `u₀ ∈ K` and a strictly increasing subsequence `φ` such that
`u (φ n)` converges weakly to `u₀` and `u₀` solves the weak variational inequality on `K` for `A`.
Boundedness is used only to extract the weakly convergent subsequence. -/
theorem exists_weak_vi_of_regularized_strong_vi_of_isBounded
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (u₀ : X) (φ : ℕ → ℕ), u₀ ∈ K ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f u₀))) ∧
      ∀ v ∈ K, 0 ≤ A v (v - u₀) := by
  obtain ⟨u₀, φ, hφ, hweak⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hX hbdd
  have hu_sub : ∀ n, u (φ n) ∈ K := fun n => hu (φ n)
  have hu₀_K : u₀ ∈ K := mem_of_weakly_tendsto_isClosed_convex hK hK_closed hu_sub hweak
  have hε_sub : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hε.comp hφ.tendsto_atTop
  exact ⟨u₀, φ, hu₀_K, hφ, hweak,
    weak_vi_of_regularized_strong_vi hA hB (fun n => hε_nonneg (φ n)) hε_sub hu_sub hweak
      fun n => hvi (φ n)⟩

/-- **Existence of a strong variational inequality solution from a bounded range.** Under the
hypotheses of `exists_weak_vi_of_regularized_strong_vi_of_isBounded`, if `A` is also hemicontinuous
on `K`, then the weak limit `u₀ ∈ K` solves the strong variational inequality on `K` for `A`. -/
theorem exists_strong_vi_of_regularized_strong_vi_of_isBounded
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    (hA_hemi : IsHemicontinuousOperator K A)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (u₀ : X) (φ : ℕ → ℕ), u₀ ∈ K ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f u₀))) ∧
      ∀ v ∈ K, 0 ≤ A u₀ (v - u₀) := by
  obtain ⟨u₀, φ, hu₀_K, hφ, hweak, hweak_vi⟩ :=
    exists_weak_vi_of_regularized_strong_vi_of_isBounded hX hK hK_closed hA hB hε_nonneg hε hu
      hvi hbdd
  exact ⟨u₀, φ, hu₀_K, hφ, hweak, strong_vi_of_weak_vi hK hA_hemi hu₀_K hweak_vi⟩

/-- **Existence of a weak variational inequality solution from an a priori bound on regularized
solutions.** In a reflexive space `X`, if `K` is closed and convex, `A` and `B` are monotone on `K`,
`0 < ε n`, `ε n → 0`, each `u n ∈ K` solves the strong variational inequality on `K` for
`A + ε n • B`, and `‖u n‖ ≤ C` for all `n`, then there exist `u₀ ∈ K` and a strictly increasing
subsequence `φ` such that `u (φ n)` converges weakly to `u₀` and `u₀` solves the weak variational
inequality on `K` for `A`. -/
theorem exists_weak_vi_of_regularized_strong_vi
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} (hA : IsMonotoneOperator K A) (hB : IsMonotoneOperator K B)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n))
    {C : ℝ} (hbound : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : X) (φ : ℕ → ℕ), u₀ ∈ K ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f u₀))) ∧
      ∀ v ∈ K, 0 ≤ A v (v - u₀) :=
  exists_weak_vi_of_regularized_strong_vi_of_isBounded hX hK hK_closed hA hB
    (fun n => (hε_pos n).le) hε hu hvi
    ((isBounded_iff_forall_norm_le).2 ⟨C, by rintro _ ⟨n, rfl⟩; exact hbound n⟩)

/-- **Existence of a strong variational inequality solution from an a priori bound on regularized
solutions.** Under the hypotheses of `exists_weak_vi_of_regularized_strong_vi`, if `A` is also
hemicontinuous on `K`, then the weak limit `u₀ ∈ K` solves the strong variational inequality on `K`
for `A`. -/
theorem exists_strong_vi_of_regularized_strong_vi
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
      ∀ v ∈ K, 0 ≤ A u₀ (v - u₀) :=
  exists_strong_vi_of_regularized_strong_vi_of_isBounded hX hK hK_closed hA hB hA_hemi
    (fun n => (hε_pos n).le) hε hu hvi
    ((isBounded_iff_forall_norm_le).2 ⟨C, by rintro _ ⟨n, rfl⟩; exact hbound n⟩)

end AnalysisBase.Monotone
