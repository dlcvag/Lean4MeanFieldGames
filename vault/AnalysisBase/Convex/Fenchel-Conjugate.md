---
type: "definition"
title: "Fenchel conjugate"
summary: "The conjugate of a function at a continuous linear functional is the supremum of the functional minus the function."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For $f : E \to [-\infty, +\infty]$, the **conjugate** is $f^*(p) = \sup_{x \in E} \bigl(p(x) - f(x)\bigr)$ for continuous linear $p$, a value in $[-\infty, +\infty]$.

## Why it matters

It's the central object of convex duality, used in the Gomes–Ricciardi paper's duality argument and the stationary paper's weak-growth case.

## Fidelity

This is Brezis (2011), Definition in Section 1.4, printed p. 10, and Ekeland and Témam (1999), Chapter I, Definition 4.1. The supremum is over the whole space, so points where $f = +\infty$ contribute $-\infty$, as in both sources. In $[-\infty, +\infty]$, $a - (+\infty) = -\infty$ for finite $a$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.conjugate`, in `AnalysisBase.Spec.Convex.Basic`

```lean
AnalysisBase.Convex.conjugate.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E → EReal) (p : StrongDual ℝ E) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
