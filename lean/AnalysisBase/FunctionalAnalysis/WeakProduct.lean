/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.WeakClosure
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Weak convergence in product spaces and weak sequential closure of convex sets

This module proves coordinate characterizations of weak convergence in binary and finite products of
real normed spaces, common weakly convergent subsequence extraction in products of reflexive spaces,
and weak sequential closedness of norm-closed convex sets:

* `AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff`: a sequence in `X × Y` converges weakly
  if and only if both of its components converge weakly.
* `AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff`: a sequence in a finite product
  `∀ i : ι, X i` (`[Fintype ι]`) converges weakly if and only if every coordinate converges weakly.
* `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod`: every bounded sequence in a
  product `X × Y` of reflexive real normed spaces has a subsequence along which both components
  converge weakly.
* `AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto`: a norm-closed convex subset `K` of a real
  normed space is weakly sequentially closed (derived from Mazur's lemma
  `exists_tendsto_convexHull_tail_of_weakly_tendsto`).
-/

open Filter Topology
open scoped BigOperators

namespace AnalysisBase.FunctionalAnalysis

/-- **Weak convergence in a binary product.** A sequence in a product `X × Y` of real normed spaces
converges weakly to `z` if and only if its first and second components converge weakly to `z.1` and
`z.2`. -/
theorem weakly_tendsto_prod_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : ℕ → X × Y} {z : X × Y} :
    (∀ f : StrongDual ℝ (X × Y), Tendsto (fun n => f (u n)) atTop (𝓝 (f z))) ↔
      (∀ fx : StrongDual ℝ X, Tendsto (fun n => fx (u n).1) atTop (𝓝 (fx z.1))) ∧
        (∀ fy : StrongDual ℝ Y, Tendsto (fun n => fy (u n).2) atTop (𝓝 (fy z.2))) := by
  constructor
  · intro h
    refine ⟨fun fx => ?_, fun fy => ?_⟩
    · simpa using h (fx.comp (ContinuousLinearMap.fst ℝ X Y))
    · simpa using h (fy.comp (ContinuousLinearMap.snd ℝ X Y))
  · rintro ⟨hx, hy⟩ f
    let fl : StrongDual ℝ X := f.comp (ContinuousLinearMap.inl ℝ X Y)
    let fr : StrongDual ℝ Y := f.comp (ContinuousLinearMap.inr ℝ X Y)
    have hdecomp : ∀ p : X × Y, f p = fl p.1 + fr p.2 := fun p =>
      (ContinuousLinearMap.comp_inl_add_comp_inr f p).symm
    simp_rw [hdecomp]
    exact (hx fl).add (hy fr)

set_option linter.unusedFintypeInType false in
/-- **Weak convergence in a finite product.** A sequence in a finite product `∀ i : ι, X i` of real
normed spaces converges weakly to `z` if and only if each coordinate sequence `fun n => u n i`
converges weakly to `z i`. -/
theorem weakly_tendsto_pi_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {u : ℕ → ∀ i, X i} {z : ∀ i, X i} :
    (∀ f : StrongDual ℝ (∀ i, X i), Tendsto (fun n => f (u n)) atTop (𝓝 (f z))) ↔
      ∀ (i : ι) (fi : StrongDual ℝ (X i)),
        Tendsto (fun n => fi (u n i)) atTop (𝓝 (fi (z i))) := by
  constructor
  · intro h i fi
    simpa using h (fi.comp (ContinuousLinearMap.proj (R := ℝ) (φ := X) i))
  · intro h f
    classical
    have hdecomp : ∀ v : ∀ i, X i,
        f v = ∑ i, f.comp (ContinuousLinearMap.single ℝ X i) (v i) := by
      intro v
      simpa [Finset.sum_apply] using
        (ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := X) f v).symm
    simp_rw [hdecomp]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      h i (f.comp (ContinuousLinearMap.single ℝ X i))

/-- **Weak sequential compactness in a product of reflexive spaces.** A bounded sequence in a
product `X × Y` of reflexive real normed spaces has a subsequence along which both components
converge weakly. -/
theorem exists_subseq_weakly_tendsto_prod {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {u : ℕ → X × Y} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : X) (y : Y) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ fx : StrongDual ℝ X, Tendsto (fun n => fx (u (φ n)).1) atTop (𝓝 (fx x))) ∧
      (∀ fy : StrongDual ℝ Y, Tendsto (fun n => fy (u (φ n)).2) atTop (𝓝 (fy y))) := by
  obtain ⟨z, φ, hφ, hweak⟩ :=
    exists_subseq_weakly_tendsto_of_reflexive (reflexive_prod hX hY) hu
  obtain ⟨hx, hy⟩ := (weakly_tendsto_prod_iff (u := fun n => u (φ n)) (z := z)).mp hweak
  exact ⟨z.1, z.2, φ, hφ, hx, hy⟩

/-- **A norm-closed convex set is weakly sequentially closed.** If `K` is convex and norm-closed,
`u n ∈ K` for all `n`, and `u n` converges weakly to `x`, then `x ∈ K`. -/
theorem mem_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {u : ℕ → E} (hu : ∀ n, u n ∈ K) {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    x ∈ K := by
  obtain ⟨y, hy_mem, hy_tendsto⟩ := exists_tendsto_convexHull_tail_of_weakly_tendsto hweak
  refine hK_closed.mem_of_tendsto hy_tendsto (Eventually.of_forall fun n => ?_)
  have hsub : u '' Set.Ici n ⊆ K := by
    rintro _ ⟨k, -, rfl⟩
    exact hu k
  exact convexHull_min hsub hK (hy_mem n)

end AnalysisBase.FunctionalAnalysis
