---
type: "definition"
title: "Subdifferential"
summary: "The subdifferential of a function at a point where it is finite is the set of continuous linear functionals supporting it there."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.subdifferential"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For $f : E \to [-\infty, +\infty]$ and $x \in E$, the **subdifferential** $\partial f(x)$ is the set of continuous linear functionals $p$ with $f(x) + p(y - x) \le f(y)$ for all $y$, when $f(x)$ is finite; it's empty when $f(x) = \pm\infty$.

## Why it matters

Optimality conditions and Fenchel equality are stated through it.

## Fidelity

This is Ekeland and Témam (1999), Chapter I, Definition 5.1, with the convention that the subdifferential is empty where $f$ isn't finite. Brezis (2011) uses the same notion in Section 1.4 and Exercise 1.8.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.subdifferential`, in `AnalysisBase.Spec.Convex.Basic`

```lean
AnalysisBase.Convex.subdifferential.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E → EReal) (x : E) : Set (StrongDual ℝ E)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
