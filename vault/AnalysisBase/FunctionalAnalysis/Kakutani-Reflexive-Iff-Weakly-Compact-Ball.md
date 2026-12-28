---
type: "theorem"
title: "Kakutani's Theorem: Reflexivity and Weak Compactness of the Unit Ball"
summary: "A real Banach space is reflexive if and only if its closed unit ball is compact in the weak topology."
tags: ["analysis", "functional-analysis", "banach-spaces", "reflexivity", "weak-topology"]
aliases: ["Brezis Theorem 3.17", "Kakutani's Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Kakutani"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space. Then $E$ is reflexive (the canonical embedding $J : E \to E''$ is surjective) if and only if the closed unit ball $B_E = \{x \in E \mid \|x\| \le 1\}$ is compact in the weak topology $\sigma(E, E')$.

## Why it matters

Kakutani's theorem is the fundamental characterization of reflexivity in functional analysis and the engine behind weak compactness of bounded sequences in reflexive Banach spaces such as $L^p$ and $W^{1,p}$ ($1 < p < \infty$).

## Proof idea

If $E$ is reflexive, the canonical map $J$ is a homeomorphism from $(E, \sigma(E, E'))$ onto $(E'', \sigma(E'', E'))$, so $B_E$ is the preimage of the weak-* compact unit ball of $E''$ (Banach–Alaoglu). Conversely, if $B_E$ is weakly compact, then $J(B_E)$ is weak-* compact, hence weak-* closed and convex in $E''$. By geometric Hahn–Banach (Goldstine's theorem), every $\xi \in B_{E''}$ must lie in $J(B_E)$, proving surjectivity of $J$.

## Fidelity

This is Brezis (2011), Theorem 3.17 (Kakutani), printed pp. 67–69. Reflexivity is expressed as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` and weak compactness of the closed unit ball as `IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)`. Vacuity check: holds for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Kakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

```lean
AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E) ↔
    IsCompact (⇑(toWeakSpace ℝ E) '' Metric.closedBall 0 1)
```

**Proof record:** [[Kakutani-Reflexive-Iff-Weakly-Compact-Ball.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
