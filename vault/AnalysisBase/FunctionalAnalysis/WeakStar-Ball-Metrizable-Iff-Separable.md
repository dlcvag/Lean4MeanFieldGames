---
type: "theorem"
title: "Metrizability of the Weak-* Unit Ball and Separability"
summary: "The closed unit ball of the continuous dual of a real normed space is metrizable in the weak-* topology if and only if the space is separable."
tags: ["analysis", "functional-analysis", "weak-star", "separability", "metrizability"]
aliases: ["Brezis Theorem 3.28"]
lean: ["AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Separability"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space. The closed unit ball $B_{E'} = \{f \in E' \mid \|f\| \le 1\}$ equipped with the weak-* topology $\sigma(E', E)$ is metrizable if and only if $E$ is separable.

## Why it matters

Combined with Banach–Alaoglu, this theorem gives sequential weak-* compactness of bounded sets in $E'$ whenever $E$ is separable, a cornerstone of weak-* compactness in $L^\infty$ and Radon measure spaces.

## Proof idea

If $E$ is separable, evaluation on a countable dense subset defines a continuous injection from the weak-* compact ball $B_{E'}$ into a metrizable countable product, hence $B_{E'}$ is metrizable. Conversely, if $B_{E'}$ is metrizable, a countable neighborhood basis at $0$ in $B_{E'}$ is dominated by a countable union $D$ of finite subsets of $E$. Any $f \in E'$ vanishing on $D$ has distance $0$ from $0$ in $B_{E'}$ after normalization, forcing $f = 0$; by Hahn–Banach, $\operatorname{span}(D)$ is dense in $E$, so $E$ is separable.

## Fidelity

This is Brezis (2011), Theorem 3.28, printed p. 74. Completeness of $E$ is not required and is omitted. Metrizability is Mathlib's `TopologicalSpace.MetrizableSpace` on the subtype `WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1` in `WeakDual ℝ E`. Vacuity check: holds for any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Separability`

**Lean:** `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace`, in `AnalysisBase.FunctionalAnalysis.Separability`

```lean
AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] :
  TopologicalSpace.MetrizableSpace ↑(⇑WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ↔
    TopologicalSpace.SeparableSpace E
```

**Proof record:** [[WeakStar-Ball-Metrizable-Iff-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
