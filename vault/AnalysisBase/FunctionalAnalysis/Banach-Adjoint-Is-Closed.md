---
type: "theorem"
title: "The Banach-space adjoint is a closed operator"
summary: "For any densely defined linear operator $A$ between real normed spaces, its Banach-space adjoint $A^*$ has closed graph."
tags: ["analysis", "functional-analysis", "unbounded-operators", "duality"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.banachAdjoint_isClosed"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real normed spaces and let $A : D(A) \subseteq E \to F$ be a densely defined linear operator. Then its [[Banach-Adjoint|Banach-space adjoint]] $A^*$ is a closed operator (its graph $G(A^*)$ is closed in $F^* \times E^*$).

## Why it matters

Closedness of $A^*$ holds even when $A$ itself is not closed, making $A^*$ a well-behaved unbounded operator for duality and reflexive biduality arguments.

## Proof idea

By `mem_banachAdjoint_graph_iff`, $G(A^*) = \bigcap_{u \in D(A)} \{(v, f) \in F^* \times E^* : -f(u) + v(Au) = 0\}$ is an intersection of closed hyperplanes in $F^* \times E^*$, hence closed.

## Fidelity

This is Brezis (2011), Proposition 2.17, printed p. 45, stated without completeness of $E$ and $F$ since completeness is not used. The challenge `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint` states the target independently.

Vacuity check: `hA : Dense (A.domain : Set E)` ensures `banachAdjoint A` takes its genuine branch; satisfied by any densely defined operator.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint`

**Lean:** `AnalysisBase.FunctionalAnalysis.banachAdjoint_isClosed`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

```lean
AnalysisBase.FunctionalAnalysis.banachAdjoint_isClosed.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
  (hA : Dense ↑A.domain) : (AnalysisBase.FunctionalAnalysis.banachAdjoint A).IsClosed
```

**Proof record:** [[Banach-Adjoint-Is-Closed.proof]]

## Lean dependencies

- [[Banach-Adjoint]]
<!-- generated:end -->
