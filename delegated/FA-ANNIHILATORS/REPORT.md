# FA-ANNIHILATORS Report

## Summary of Work

We proposed and proved all four results from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Sections 1.3 and 2.5, in `docs/proposals/FA-ANNIHILATORS.md` and `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean` (namespace `AnalysisBase.FunctionalAnalysis`):

1. **Corollary 1.8 (`Dense-Subspace-Iff-Annihilator-Trivial`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot` (together with the explicit functional form `dense_subspace_iff_forall_dual_eq_zero`).
   - Shows that for any linear subspace `F : Submodule ℝ E` of a real normed space `E`, `Dense (F : Set E) ↔ F.orthogonalBilin (topDualPairing ℝ E).flip = ⊥`.

2. **Proposition 1.9 and Remark 6 (`Annihilator-Biorthogonal-Closure`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure` (combining `orthogonalBilin_orthogonalBilin_eq_topologicalClosure`, `topologicalClosure_le_orthogonalBilin_orthogonalBilin`, and `orthogonalBilin_orthogonalBilin_eq_weakDual_topologicalClosure`).
   - Proves that for `M : Submodule ℝ E`, `(M^\perp)^\perp = M.topologicalClosure`, and for `N : Submodule ℝ (StrongDual ℝ E)`, `(N^\perp)^\perp` contains `N.topologicalClosure` and equals the weak-* closure `(N.map StrongDual.toWeakDual.toLinearMap).topologicalClosure.comap StrongDual.toWeakDual.toLinearMap`.

3. **Proposition 2.14 and Corollary 2.15 (`Annihilator-Sum-Intersection`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection`.
   - Proves that for closed subspaces `G, L : Submodule ℝ E`:
     - `(G^\perp ⊔ L^\perp)^\perp = G ⊓ L`,
     - `(G ⊔ L)^\perp = G^\perp ⊓ L^\perp`,
     - `G^\perp ⊔ L^\perp ≤ (G ⊓ L)^\perp`,
     - `(G^\perp ⊓ L^\perp)^\perp = (G ⊔ L).topologicalClosure`.

4. **Theorem 2.16 (`Closed-Sum-Iff-Annihilator-Sum-Closed`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed` (together with **Theorem 2.10** `exists_add_decomposition_norm_le_of_isClosed_sup`, `annihilator_sup_eq_annihilator_inf_of_isClosed_sup`, and `isClosed_sup_of_isClosed_annihilator_sup`).
   - Proves the equivalence of all four conditions in Brezis Theorem 2.16 for closed subspaces `G, L` of a Banach space `E`:
     - (a) `IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)`,
     - (b) `IsClosed ((G^\perp ⊔ L^\perp : Submodule ℝ (StrongDual ℝ E)) : Set (StrongDual ℝ E))`,
     - (c) `G ⊔ L = (G^\perp ⊓ L^\perp)^\perp`,
     - (d) `G^\perp ⊔ L^\perp = (G ⊓ L)^\perp`.

## Mathlib Representation and Surprises

- **No new definitions needed:** Mathlib's `Submodule.orthogonalBilin` (`Mathlib/LinearAlgebra/SesquilinearForm/Orthogonal.lean`) paired with `(topDualPairing ℝ E).flip : E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ` and `topDualPairing ℝ E : StrongDual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ` directly expresses Brezis's $M^\perp \subset E'$ and $N^\perp \subset E$ as submodules, with the Galois connection and `Submodule.orthogonalBilin_sup` already in place.
- **Weak-* biorthogonal identity:** Mathlib's `WeakBilin.locallyConvexSpace` and `LinearMap.dualEmbedding_surjective` (`Mathlib/Analysis/LocallyConvex/WeakDual.lean`) allowed a direct geometric Hahn–Banach proof in `WeakDual ℝ E` that `(N^\perp)^\perp` equals the weak-* closure of `N`. Because `WeakDual ℝ E` is a `def` rather than an `abbrev` for `WeakBilin (topDualPairing ℝ E)`, we provided `WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)` locally to typeclass search.
- **Direct Hahn–Banach proof of the dual distance step in Theorem 2.16 `(b) ⇒ (a)`:** Brezis's proof of `(b) ⇒ (a)` invokes Fenchel–Rockafellar (`Theorem 1.12`) to identify $\operatorname{dist}(f, G^\perp) = \|f|_G\|_{G'}$. Instead of routing through convex conjugates and `Metric.infDist`, we observed that norm-preserving Hahn–Banach extension (`exists_extension_norm_eq G (f.comp G.subtypeL)`) immediately attains the distance: every $f \in E'$ decomposes as $f = g_G + h_G$ with $g_G \in G^\perp$ and $\|h_G\| = \|f|_G\|_{G'}$. Combining these decompositions for $G$ and $L$ with the Banach open-mapping decomposition on $G^\perp + L^\perp$ yields the dual seminorm estimate `dual_apply_le_of_annihilator_decomp` directly.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.Annihilators check_axioms` succeeded with zero errors.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.Annihilators` verified that only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
- `python3 tools/mfg.py check` passed.
