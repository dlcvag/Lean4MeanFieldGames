/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Annihilators, Biorthogonal Closures, and Closed Sums of Subspaces

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Corollary 1.8, Proposition 1.9 and Remark 6, Proposition 2.14 and Corollary 2.15,
and Theorem 2.16.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Corollary 1.8.** A linear subspace `F` of a real normed space `E` is dense if and
only if its annihilator in `StrongDual ℝ E` is trivial (`= ⊥`). -/
theorem dense_subspace_iff_annihilator_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Submodule ℝ E) :
    Dense (F : Set E) ↔ F.orthogonalBilin (topDualPairing ℝ E).flip = ⊥ := by
  sorry

/-- **Brezis, Proposition 1.9 and Remark 6.** Combined biorthogonal closure theorem for subspaces
`M` of `E` and `N` of `StrongDual ℝ E`. -/
theorem annihilator_biorthogonal_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (N : Submodule ℝ (StrongDual ℝ E)) :
    (M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      M.topologicalClosure ∧
    N.topologicalClosure ≤
      (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip ∧
    (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip =
      (N.map StrongDual.toWeakDual.toLinearMap).topologicalClosure.comap
        StrongDual.toWeakDual.toLinearMap := by
  sorry

/-- **Brezis, Proposition 2.14 and Corollary 2.15.** Orthogonal expressions for sums and
intersections of closed subspaces `G` and `L` of a real normed space `E`. -/
theorem annihilator_sum_intersection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G L : Submodule ℝ E) (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    (G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      G ⊓ L ∧
    (G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip =
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip ∧
    G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip ≤
      (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip ∧
    (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      (G ⊔ L).topologicalClosure := by
  sorry

/-- **Brezis, Theorem 2.16.** Equivalence of closedness of `G ⊔ L` and `G^\perp ⊔ L^\perp` and
the corresponding biorthogonal equalities for closed subspaces `G` and `L` of a real Banach space
`E`. -/
theorem closed_sum_iff_annihilator_sum_closed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      IsClosed ((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)) :
          Set (StrongDual ℝ E))) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G ⊔ L = (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E)) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip =
          (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip) := by
  sorry

end AnalysisBase.FunctionalAnalysis
