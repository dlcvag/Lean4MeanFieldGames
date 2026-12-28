---
type: "theorem"
title: "Metrizability of the Weak Unit Ball and Dual Separability"
summary: "The closed unit ball of a real normed space is metrizable in the weak topology if and only if its continuous dual is separable."
tags: ["analysis", "functional-analysis", "weak-topology", "separability", "metrizability"]
aliases: ["Brezis Theorem 3.29", "Brezis Exercise 3.24"]
lean: ["AnalysisBase.FunctionalAnalysis.metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Separability"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space. The closed unit ball $B_E = \{x \in E \mid \|x\| \le 1\}$ equipped with the weak topology $\sigma(E, E')$ is metrizable if and only if the continuous dual $E'$ is separable.

## Why it matters

This characterizes exactly when weak convergence on bounded subsets of $E$ is governed by a metric, allowing sequential topological arguments in the weak topology.

## Proof idea

If $E'$ is separable, the weak-* closed unit ball of $E''$ is metrizable by Theorem 3.28, and the canonical embedding identifies $(B_E, \sigma(E, E'))$ with a subspace of $(B_{E''}, \sigma(E'', E'))$, which is therefore metrizable. Conversely, if $B_E$ is weakly metrizable, a countable neighborhood basis at $0$ is controlled by a countable set $D \subseteq E'$; using finite-set Goldstine (Helly's lemma) and Hahn–Banach, any $\xi \in E''$ vanishing on $D$ vanishes identically, so $\operatorname{span}(D)$ is dense in $E'$ and $E'$ is separable.

## Fidelity

This combines Brezis (2011), Theorem 3.29 (printed p. 74, reverse direction) and Exercise 3.24 (printed p. 85, forward direction) into a biconditional for any real normed space $E$ (without requiring completeness). Metrizability is `TopologicalSpace.MetrizableSpace` on `(toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall (0 : E) 1` in `WeakSpace ℝ E`. Vacuity check: holds for any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Separability`

**Lean:** `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual`, in `AnalysisBase.FunctionalAnalysis.Separability`

```lean
AnalysisBase.FunctionalAnalysis.metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] :
  TopologicalSpace.MetrizableSpace ↑(⇑(toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall 0 1) ↔
    TopologicalSpace.SeparableSpace (StrongDual ℝ E)
```

**Proof record:** [[Weak-Ball-Metrizable-Iff-Dual-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
