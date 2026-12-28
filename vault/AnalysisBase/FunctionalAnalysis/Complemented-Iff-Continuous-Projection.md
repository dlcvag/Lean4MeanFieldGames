---
type: "theorem"
title: "Complemented Subspaces via Continuous Projections and Right Inverses"
summary: "A closed subspace of a Banach space has a closed complement if and only if it is the range of a continuous linear projection, and a surjective bounded operator has a continuous right inverse if and only if its kernel is complemented."
tags: ["analysis", "functional-analysis", "banach-spaces", "open-mapping", "complemented-subspaces"]
aliases: ["Brezis Theorem 2.12"]
lean: ["AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces, let $G \subseteq E$ be a closed linear subspace, and let $T : E \to F$ be a surjective continuous linear operator. Then:
- $G$ admits a closed algebraic complement $L \subseteq E$ ($L$ closed, $G \cap L = \{0\}$, and $G + L = E$) if and only if there exists a continuous linear projection $P \in \mathcal{L}(E, E)$ satisfying $P \circ P = P$ and $R(P) = G$;
- $T$ admits a continuous linear right inverse $S \in \mathcal{L}(F, E)$ satisfying $T \circ S = \mathrm{id}_F$ if and only if $\ker T$ admits a closed algebraic complement in $E$.

## Why it matters

This connects topological splitting of Banach spaces directly to bounded idempotent projections and continuous linear right inverses of surjective operators.

## Proof idea

For a closed complement $L$ of $G$, the open mapping theorem makes the algebraic projection onto $G$ along $L$ continuous; conversely, for a continuous idempotent $P$, $\ker P$ is a closed complement of $R(P) = G$. For a surjective $T$, if $T \circ S = \mathrm{id}_F$ then $S \circ T$ is a continuous projection with kernel $\ker T$; conversely, if $L$ is a closed complement of $\ker T$, then $T|_L : L \to F$ is a continuous bijection between Banach spaces, whose bounded inverse $S : F \to L \hookrightarrow E$ satisfies $T \circ S = \mathrm{id}_F$.

## Fidelity

This combines Brezis (2011), Chapter 2, Section 2.4, discussion on printed pp. 38–39 and Theorem 2.12 on printed p. 39. Algebraic complementation is Mathlib's `IsCompl`. Vacuity check: holds for any closed subspace $G \subseteq E$ and surjective $T : E \to_L F$ between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

**Lean:** `AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

```lean
AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : Submodule ℝ E) (hG : IsClosed ↑G)
  (T : E →L[ℝ] F) (hT : Function.Surjective ⇑T) :
  ((∃ L, IsClosed ↑L ∧ IsCompl G L) ↔ ∃ P, P ∘SL P = P ∧ (↑P).range = G) ∧
    ((∃ S, T ∘SL S = ContinuousLinearMap.id ℝ F) ↔ ∃ L, IsClosed ↑L ∧ IsCompl (↑T).ker L)
```

**Proof record:** [[Complemented-Iff-Continuous-Projection.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
