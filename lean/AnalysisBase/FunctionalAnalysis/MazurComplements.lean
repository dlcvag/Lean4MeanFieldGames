/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Mazur's lemma and bounded decompositions in closed sums of closed subspaces

This module proves two results from Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, Chapters 2–3:

* `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto` (**Mazur's lemma**,
  Brezis, Corollary 3.8, p. 61): in a real normed space, if a sequence `u n` converges weakly to
  `x`, then some sequence `y n` of convex combinations of the `u n` (`y n ∈ convexHull ℝ (range u)`)
  converges strongly (in norm) to `x`.
* `AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add` (Brezis,
  Theorem 2.10, p. 37): if `G` and `L` are closed linear subspaces of a real Banach space `E` such
  that `G + L` is closed, then there exists a constant `C ≥ 0` such that every `z ∈ G + L` can be
  written as `z = x + y` with `x ∈ G`, `y ∈ L`, `‖x‖ ≤ C * ‖z‖`, and `‖y‖ ≤ C * ‖z‖`.
-/

open Filter Topology Set

namespace AnalysisBase.FunctionalAnalysis

/-- **Mazur's lemma** (Brezis, Corollary 3.8, p. 61): in a real normed space, if `u n` converges
weakly to `x`, then there exists a sequence `y n` in the convex hull of the `u n` that converges
strongly (in norm) to `x`. -/
theorem exists_tendsto_convexHull_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ y : ℕ → E, (∀ n, y n ∈ convexHull ℝ (Set.range u)) ∧ Tendsto y atTop (𝓝 x) := by
  have hw : Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ E).flip)
      fun _ _ h => ?_).mpr hweak
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (DFunLike.congr_fun h f)
  have hmem_weak : toWeakSpace ℝ E x ∈ closedConvexHull ℝ (toWeakSpace ℝ E '' Set.range u) := by
    rw [closedConvexHull_eq_closure_convexHull]
    refine mem_closure_of_tendsto hw (Eventually.of_forall fun n => ?_)
    exact subset_convexHull ℝ _ ⟨u n, ⟨n, rfl⟩, rfl⟩
  rw [← toWeakSpace_closedConvexHull_eq, (toWeakSpace ℝ E).injective.mem_set_image,
    closedConvexHull_eq_closure_convexHull] at hmem_weak
  exact mem_closure_iff_seq_limit.mp hmem_weak

/-- **Bounded decomposition in a closed sum of closed subspaces** (Brezis, Theorem 2.10, p. 37): if
`G` and `L` are closed linear subspaces of a real Banach space `E` such that `G + L` is closed,
then there exists `C ≥ 0` such that every `z ∈ G + L` admits a decomposition `z = x + y` with
`x ∈ G`, `y ∈ L`, `‖x‖ ≤ C * ‖z‖`, and `‖y‖ ≤ C * ‖z‖`. -/
theorem exists_decomposition_norm_le_of_isClosed_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    (hGL : IsClosed ((G + L : Submodule ℝ E) : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ G + L, ∃ x ∈ G, ∃ y ∈ L,
      z = x + y ∧ ‖x‖ ≤ C * ‖z‖ ∧ ‖y‖ ≤ C * ‖z‖ := by
  have : CompleteSpace G := hG.completeSpace_coe
  have : CompleteSpace L := hL.completeSpace_coe
  have : CompleteSpace ↥(G + L) := hGL.completeSpace_coe
  let T_lin : G × L →ₗ[ℝ] ↥(G + L) :=
    { toFun := fun p => ⟨(p.1 : E) + (p.2 : E), Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q => by
        ext
        simp [add_add_add_comm]
      map_smul' := fun c p => by
        ext
        simp [smul_add] }
  let T : G × L →L[ℝ] ↥(G + L) :=
    T_lin.mkContinuous 2 fun p => by
      change ‖(p.1 : E) + (p.2 : E)‖ ≤ 2 * ‖p‖
      calc
        ‖(p.1 : E) + (p.2 : E)‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_add_le (p.1 : E) (p.2 : E)
        _ ≤ ‖p‖ + ‖p‖ := add_le_add (norm_fst_le p) (norm_snd_le p)
        _ = 2 * ‖p‖ := (two_mul ‖p‖).symm
  have hsurj : Function.Surjective T := by
    rintro ⟨z, hz⟩
    rw [Submodule.add_eq_sup, Submodule.mem_sup] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  obtain ⟨C, hC_pos, hC⟩ := T.exists_preimage_norm_le hsurj
  refine ⟨C, hC_pos.le, fun z hz => ?_⟩
  obtain ⟨⟨x, y⟩, hxy, hnorm⟩ := hC ⟨z, hz⟩
  have hz_eq : z = (x : E) + (y : E) := (Subtype.ext_iff.mp hxy).symm
  refine ⟨x, x.2, y, y.2, hz_eq, ?_, ?_⟩
  · exact (norm_fst_le (x, y)).trans hnorm
  · exact (norm_snd_le (x, y)).trans hnorm

end AnalysisBase.FunctionalAnalysis
