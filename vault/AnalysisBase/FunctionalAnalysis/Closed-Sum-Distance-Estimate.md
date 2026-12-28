---
type: "theorem"
title: "Distance Estimate for Closed Sums of Closed Subspaces"
summary: "If G, L, and G + L are closed subspaces of a real Banach space, then the distance to G cap L is bounded by a constant multiple of the sum of distances to G and L."
tags: ["analysis", "functional-analysis", "banach-spaces", "open-mapping"]
aliases: ["Brezis Corollary 2.11"]
lean: ["AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, and let $G$ and $L$ be closed linear subspaces of $E$ such that $G + L$ is closed in $E$. Then there exists a constant $C \ge 0$ such that for every $x \in E$,

$$\operatorname{dist}(x, G \cap L) \le C\bigl(\operatorname{dist}(x, G) + \operatorname{dist}(x, L)\bigr).$$

## Why it matters

This quantitative regularity bound shows that two closed subspaces with closed sum meet at a positive angle, controlling the distance to their intersection by the sum of distances to each factor.

## Proof idea

Because $G$, $L$, and $G + L$ are closed in the Banach space $E$, the addition map $G \times L \to G + L$ is a continuous surjection between Banach spaces. By the open mapping theorem, every $a - b \in G + L$ decomposes as $a' + b'$ with $\|a'\| \le C_0 \|a - b\|$. Then $a - a' = b + b' \in G \cap L$, giving $\operatorname{dist}(x, G \cap L) \le (1 + C_0)(\|x - a\| + \|x - b\|)$, and taking the infimum over $a \in G$ and $b \in L$ yields the bound.

## Fidelity

This is Brezis (2011), Corollary 2.11, printed p. 38. Distances are expressed via Mathlib's `Metric.infDist`, and completeness of $E$ via `[CompleteSpace E]`. Vacuity check: $G$ and $L$ are nonempty (both contain $0$), so `Metric.infDist` is the true distance and never defaults to $0$ on an empty set.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange`

**Lean:** `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

```lean
AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
  (hG : IsClosed ↑G) (hL : IsClosed ↑L) (hGL : IsClosed ↑(G ⊔ L)) :
  ∃ C ≥ 0, ∀ (x : E), Metric.infDist x (↑G ⊓ ↑L) ≤ C * (Metric.infDist x ↑G + Metric.infDist x ↑L)
```

**Proof record:** [[Closed-Sum-Distance-Estimate.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
