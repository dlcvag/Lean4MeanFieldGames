---
type: "theorem"
title: "Separability of the Dual Implies Separability"
summary: "If the continuous dual of a real normed space is separable, then the space itself is separable."
tags: ["analysis", "functional-analysis", "separability"]
aliases: ["Brezis Theorem 3.26"]
lean: ["AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Separability"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space. If its continuous dual $E'$ is separable, then $E$ is separable.

## Why it matters

This is a standard criterion for establishing separability of Banach spaces (such as $L^p$ for $1 < p < \infty$ or reflexive spaces with separable dual) and feeds directly into weak metrizability and sequential weak compactness.

## Proof idea

Choose a countable dense subset $(f_n)$ of the unit sphere of $E'$, pick unit vectors $x_n \in E$ with $f_n(x_n) \ge 1/2$, and show by Hahn–Banach that the closed linear span of $\{x_n\}$ equals $E$ (any functional vanishing on all $x_n$ has distance at least $1/2$ from every $f_n$, forcing it to be $0$).

## Fidelity

This is Brezis (2011), Theorem 3.26, printed p. 73. Completeness of $E$ is not required and is omitted; separability is Mathlib's `TopologicalSpace.SeparableSpace`. Vacuity check: holds for any real normed space $E$ with separable `StrongDual ℝ E`, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Separability`

**Lean:** `AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace`, in `AnalysisBase.FunctionalAnalysis.Separability`

```lean
AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
  TopologicalSpace.SeparableSpace E
```

**Proof record:** [[Separable-Dual-Implies-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
