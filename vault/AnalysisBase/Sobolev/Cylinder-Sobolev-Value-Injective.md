---
type: "theorem"
title: "A cylinder Sobolev jet is determined by its value"
summary: "The value projection from the cylinder Sobolev graph to cylinder Lp is injective."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.valueMap_injective"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-SOBOLEV-VALUE-INJECTIVE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
review: "agent"
---

## Statement

For $d\in\mathbb N$, $T\in\mathbb R$ and $1\le p\le\infty$, the value map
$W\to L^p(\mu_{d,T})$, for the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$, on the [[Cylinder-Sobolev-Space|cylinder Sobolev graph]] is injective:
two graph elements with the same value class have the same time and spatial derivative classes.

## Why it matters

It justifies identifying a Sobolev graph element with a function, as in the usual
definition of $W^{1,p}$, and lets norms and constraints be written in terms of the value alone.

## Proof idea

By linearity it suffices that a graph element with zero value has zero derivatives.
Each derivative is then a weak derivative of $0$, as is $0$ itself, so
[[Cylinder-Weak-Time-Derivative-Unique]] and [[Cylinder-Weak-Space-Derivative-Unique]] give
that the derivatives vanish almost everywhere.

## Fidelity

This is the graph form of the remark in Brezis, §9.1, printed p. 263, footnote 2, that weak
derivatives are unique; it is a project corollary rather than a numbered result. All real $T$ are allowed; when $T\le0$ the cylinder measure is zero and the statement holds trivially. The exponent condition `Fact (1 ≤ p)` includes $p=\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.valueMap_injective`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.valueMap_injective (d : ℕ) (T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
  Function.Injective ⇑(AnalysisBase.Sobolev.Cylinder.valueMap d T p)
```

**Proof record:** [[Cylinder-Sobolev-Value-Injective.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
