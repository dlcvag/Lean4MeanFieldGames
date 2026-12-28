---
type: "theorem"
title: "Bounded Decomposition in a Closed Sum of Closed Subspaces"
summary: "If G, L, and G + L are closed subspaces of a real Banach space, every element of G + L decomposes as x + y with x in G, y in L, and both norms bounded by a constant multiple of the sum's norm."
tags: ["analysis", "functional-analysis", "banach-spaces", "open-mapping"]
aliases: ["Brezis Theorem 2.10"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.MazurComplements"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, and let $G$ and $L$ be closed linear subspaces of $E$ such that $G + L$ is closed in $E$. Then there exists a constant $C \ge 0$ such that for every $z \in G + L$, there exist $x \in G$ and $y \in L$ with

$$z = x + y, \qquad \|x\| \le C \|z\|, \qquad \|y\| \le C \|z\|.$$

## Why it matters

This open-mapping bound controls the norms of the summands in a closed sum of subspaces and is the key quantitative step in both the closed-sum distance estimate and the closed-sum annihilator theorem.

## Proof idea

Since $G$, $L$, and $G + L$ are closed in the Banach space $E$, they are Banach spaces, and the addition map $T : G \times L \to G + L$, $(x, y) \mapsto x + y$, is a continuous linear surjection. By the open mapping theorem (`ContinuousLinearMap.exists_preimage_norm_le`), every $z \in G + L$ has a preimage $(x, y)$ with $\max(\|x\|, \|y\|) \le C \|z\|$.

## Fidelity

This is Brezis (2011), Theorem 2.10, printed p. 37. The Lean statement uses `G + L` for the submodule sum and `[CompleteSpace E]` for completeness. Vacuity check: holds for any closed subspaces $G, L$ with closed sum in a real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.MazurComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add`, in `AnalysisBase.FunctionalAnalysis.MazurComplements`

```lean
AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
  (hG : IsClosed ↑G) (hL : IsClosed ↑L) (hGL : IsClosed ↑(G + L)) :
  ∃ C, 0 ≤ C ∧ ∀ z ∈ G + L, ∃ x ∈ G, ∃ y ∈ L, z = x + y ∧ ‖x‖ ≤ C * ‖z‖ ∧ ‖y‖ ≤ C * ‖z‖
```

**Proof record:** [[Closed-Sum-Bounded-Decomposition.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
