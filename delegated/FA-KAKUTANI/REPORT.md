# FA-KAKUTANI Report

## Summary

Formalized and proved the four results from Section 3.5 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, printed pp. 67–71):

1. `AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact` (Brezis, Corollary 3.22, p. 71): in a reflexive real normed space $E$, every bounded, closed, convex subset $K \subset E$ is compact in the weak topology $\sigma(E, E^\star)$, proved by combining Banach–Alaoglu weak-star compactness via `NormedSpace.isCompact_closure_of_isBounded` with Mazur's lemma (`Convex.toWeakSpace_closure`).
2. `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball` (Brezis, Theorem 3.17, Kakutani, pp. 67–69): a real Banach space $E$ is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`) if and only if its closed unit ball is compact in the weak topology $\sigma(E, E^\star)$ (`IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)`). The forward direction applies `closed_convex_bounded_weakly_compact`; the reverse direction shows that the canonical image of the closed unit ball in `WeakDual ℝ (StrongDual ℝ E)` is compact (hence closed) and convex, and uses geometric Hahn–Banach (`geometric_hahn_banach_closed_point`) together with the weak-* dual representation theorem (`LinearMap.dualEmbedding_surjective`) to show that it contains the closed unit ball of the bidual.
3. `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive` (Brezis, Corollary 3.21, pp. 70–71): a real Banach space $E$ is reflexive if and only if its strong dual `StrongDual ℝ E` is reflexive. The forward direction pulls back elements of $E^{\star\star\star}$ along `NormedSpace.inclusionInDoubleDual ℝ E`; the reverse direction applies the forward direction to `StrongDual ℝ E` to obtain reflexivity of $E^{\star\star}$, uses `reflexive_of_isClosed` on the complete (hence closed) isometric range of `NormedSpace.inclusionInDoubleDualLi ℝ`, and transports reflexivity back to $E$.
4. `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists` (Brezis, Corollary 3.23, p. 71): on a closed convex subset $A$ of a reflexive real Banach space $E$, every proper (`∀ x ∈ A, φ x ≠ ⊥` and `∃ a ∈ A, φ a ≠ ⊤`), convex-epigraph, lower semicontinuous, coercive (`Tendsto φ (Filter.principal A ⊓ Bornology.cobounded E) (𝓝 ⊤)`) functional $\varphi : E \to \overline{\mathbb{R}}$ attains its minimum on $A$.

## Files Created

- `docs/proposals/FA-KAKUTANI.md`
- `lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean`
- `delegated/FA-KAKUTANI/REPORT.md`
