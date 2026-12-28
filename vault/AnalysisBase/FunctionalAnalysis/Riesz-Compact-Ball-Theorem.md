---
type: "theorem"
title: "Riesz's compact unit ball theorem"
summary: "The closed unit ball of a real normed space is compact in norm if and only if the space is finite-dimensional."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isCompact_closedBall_iff_finiteDimensional"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactOperatorBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "FiniteDimensional.of_isCompact_closedBall₀"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space. The closed unit ball $B_E = \{x \in E : \|x\| \le 1\}$ is compact in $E$ if and only if $E$ is finite-dimensional over $\mathbb{R}$.

## Why it matters

Riesz's theorem explains why bounded sequences in infinite-dimensional function spaces fail to have norm-convergent subsequences, necessitating weak topologies, compact embeddings (such as Rellich--Kondrachov), or equicontinuity criteria to pass to limits in PDEs.

## Proof idea

If $E$ is finite-dimensional over $\mathbb{R}$, it is a proper metric space, so every closed ball is compact. Conversely, if $E$ were infinite-dimensional, Riesz's lemma would inductively produce a sequence of unit vectors $(u_n)$ with $\|u_n - u_m\| \ge 1/2$ for $m < n$, which admits no convergent subsequence and contradicts compactness of $B_E$.

## Fidelity

Brezis (2011), Theorem 6.5, printed p. 160. Brezis states the nontrivial forward implication (if $B_E$ is compact, then $E$ is finite-dimensional), taking the converse as standard; the Lean declaration states the full equivalence `IsCompact (Metric.closedBall (0 : E) 1) ↔ FiniteDimensional ℝ E`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.isCompact_closedBall_iff_finiteDimensional`, in `AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`

```lean
AnalysisBase.FunctionalAnalysis.isCompact_closedBall_iff_finiteDimensional.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] :
  IsCompact (Metric.closedBall 0 1) ↔ FiniteDimensional ℝ E
```

**Proof record:** [[Riesz-Compact-Ball-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
