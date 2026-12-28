/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: weak convergence in product spaces and weak sequential closure of convex sets
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Weak convergence in a binary product.** A sequence in a product `X × Y` of real normed spaces
converges weakly to `z` if and only if its first and second components converge weakly to `z.1` and
`z.2`. -/
theorem weakly_tendsto_prod_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : ℕ → X × Y} {z : X × Y} :
    (∀ f : StrongDual ℝ (X × Y), Tendsto (fun n => f (u n)) atTop (𝓝 (f z))) ↔
      (∀ fx : StrongDual ℝ X, Tendsto (fun n => fx (u n).1) atTop (𝓝 (fx z.1))) ∧
        (∀ fy : StrongDual ℝ Y, Tendsto (fun n => fy (u n).2) atTop (𝓝 (fy z.2))) := by
  sorry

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
  sorry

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
  sorry

/-- **A norm-closed convex set is weakly sequentially closed.** If `K` is convex and norm-closed,
`u n ∈ K` for all `n`, and `u n` converges weakly to `x`, then `x ∈ K`. -/
theorem mem_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {u : ℕ → E} (hu : ∀ n, u n ∈ K) {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    x ∈ K := by
  sorry

end AnalysisBase.FunctionalAnalysis
