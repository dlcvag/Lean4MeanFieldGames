---
type: "theorem"
title: "Graph of the Banach-space adjoint as an annihilator"
summary: "For a densely defined linear operator $A$, $(v, f) \\in G(A^*)$ if and only if $-f(u) + v(Au) = 0$ on $D(A)$, so $\\mathcal{I}(G(A^*)) = G(A)^\\perp$."
tags: ["analysis", "functional-analysis", "unbounded-operators", "duality"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_graph_iff", "AnalysisBase.FunctionalAnalysis.banachAdjoint_graph_skewSwap_eq_orthogonalBilin"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real normed spaces and let $A : D(A) \subseteq E \to F$ be a densely defined linear operator, with [[Banach-Adjoint|Banach-space adjoint]] $A^*$. Then:

1. for all $v \in F^*$ and $f \in E^*$, the pair $(v, f)$ belongs to the graph $G(A^*)$ if and only if $-f(u) + v(Au) = 0$ for all $u \in D(A)$;
2. under the canonical linear isomorphism $\mathcal{I} : F^* \times E^* \to (E \times F)^*$ sending $(v, f)$ to $(u, y) \mapsto -f(u) + v(y)$, the image $\mathcal{I}(G(A^*))$ equals the annihilator $G(A)^\perp \subseteq (E \times F)^*$.

## Why it matters

Identifying $G(A^*)$ with the annihilator $G(A)^\perp$ immediately yields closedness of $A^*$ and drives the Hahn–Banach proof of $A^{**} = A$ on reflexive Banach spaces.

## Proof idea

Part (1) follows directly from the defining duality equation and uniqueness of continuous extension on the dense domain $D(A)$. Part (2) translates (1) through the skew-swap equivalence $(v, f) \mapsto (-f, v)$ composed with the canonical identification $E^* \times F^* \simeq (E \times F)^*$.

## Fidelity

This is Brezis (2011), Section 2.6, graph orthogonality relation $\mathcal{I}[G(A^*)] = G(A)^\perp$, printed p. 45, stated without completeness of $E$ and $F$. The challenge `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint` states the target independently.

Vacuity check: `hA : Dense (A.domain : Set E)` guarantees `banachAdjoint A` takes its genuine extension branch; satisfied by any bounded linear operator on $E$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint`

**Lean:** `AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_graph_iff`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

```lean
AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_graph_iff.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
  (hA : Dense ↑A.domain) (v : StrongDual ℝ F) (f : StrongDual ℝ E) :
  (v, f) ∈ (AnalysisBase.FunctionalAnalysis.banachAdjoint A).graph ↔
    ∀ (u : ↥A.domain), -f ↑u + v (↑A u) = 0
```

**Proof record:** [[Banach-Adjoint-Graph-Orthogonal.proof]]

## Lean dependencies

- [[Banach-Adjoint]]
<!-- generated:end -->
