# FA-CLOSED-RANGE Report

## Summary of Work

We proposed and proved all four results from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Sections 2.4, 2.6, and 2.7, in `docs/proposals/FA-CLOSED-RANGE.md` and `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean` (namespace `AnalysisBase.FunctionalAnalysis`):

1. **Corollary 2.11 (`Closed-Sum-Distance-Estimate`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate`.
   - Proves that for closed subspaces `G, L : Submodule ℝ E` of a Banach space `E` with `G ⊔ L` closed, there exists `C ≥ 0` such that for all `x : E`,
     `Metric.infDist x (G ⊓ L : Set E) ≤ C * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E))`.

2. **Theorem 2.19 (`Closed-Range-Theorem`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.closed_range_theorem` (along with the Brezis Corollary 2.18 orthogonality lemmas `ker_precomp_eq_orthogonalBilin_range`, `orthogonalBilin_ker_precomp_eq_topologicalClosure_range`, and `range_precomp_le_orthogonalBilin_ker`).
   - Stated for a bounded linear operator `A : E →L[ℝ] F` between real Banach spaces `E` and `F`, with Banach adjoint `(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`.
   - Proves the equivalence of:
     - (i) `IsClosed (A.range : Set F)`,
     - (ii) `IsClosed ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range : Set (StrongDual ℝ E))`,
     - (iii) `A.range = ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker).orthogonalBilin (topDualPairing ℝ F)`,
     - (iv) `(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range = A.ker.orthogonalBilin (topDualPairing ℝ E).flip`.

3. **Theorem 2.20 (`Surjective-Iff-Adjoint-Bounded-Below`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below`.
   - Proves that for `A : E →L[ℝ] F` between real Banach spaces, `Function.Surjective A` is equivalent to `∃ C > 0, ∀ v : StrongDual ℝ F, ‖v‖ ≤ C * ‖(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v‖` and to `(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker = ⊥ ∧ IsClosed ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range : Set (StrongDual ℝ E))`.

4. **Theorem 2.21 (`Adjoint-Surjective-Iff-Bounded-Below`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below`.
   - Proves that for `A : E →L[ℝ] F` between real Banach spaces, `Function.Surjective (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)` is equivalent to `∃ C > 0, ∀ u : E, ‖u‖ ≤ C * ‖A u‖` and to `A.ker = ⊥ ∧ IsClosed (A.range : Set F)`.

## Design Notes and Surprises

- **Direct proof of the Closed Range Theorem for bounded operators:** Rather than routing through product graphs $G(A) \subset E \times F$ and dual product isomorphisms $(E \times F)' \simeq E' \times F'$, we proved `(i) ⇒ (iv)` directly by applying `A.rangeRestrict.exists_preimage_norm_le` on the Banach space `LinearMap.range A` and extending the well-defined quotient functional via `exists_extension_norm_eq`, and proved `(ii) ⇒ (i)` by applying `A*.rangeRestrict.exists_preimage_norm_le` to obtain the dual bound `‖v y‖ ≤ C * ‖A* v‖ * ‖y‖` on `(LinearMap.range A).topologicalClosure`, followed by geometric Hahn–Banach separation on `closure (T '' closedBall 0 1)` and the Banach open-mapping geometric series.
- **Reusing Mathlib's `antilipschitz_of_injective_of_isClosed_range`:** Mathlib (`Mathlib/Analysis/Normed/Operator/Banach.lean`) already proves `ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective` and `antilipschitz_of_injective_of_isClosed_range`, which immediately give the equivalence `(b) ↔ (c)` in both Theorem 2.20 and Theorem 2.21.
- **Avoiding declaration collisions across sibling tasks:** All general annihilator helper lemmas in `ClosedRange.lean` are marked `private` so that landing both `FA-ANNIHILATORS` and `FA-CLOSED-RANGE` into `namespace AnalysisBase.FunctionalAnalysis` causes no duplicate declaration names.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.ClosedRange check_axioms` passed.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.ClosedRange` confirmed only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed.
