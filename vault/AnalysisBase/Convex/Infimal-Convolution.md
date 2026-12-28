---
type: "definition"
title: "Infimal convolution"
summary: "The infimal convolution of two functions is the infimum of their sum over all ways of splitting a point."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.infConvolution"]
task: ""
sources: ["Ekeland"]
authored_by: ["claude"]
---

## Statement

For $f, g : E \to [-\infty, +\infty]$, the **infimal convolution** is $(f \mathbin{\square} g)(x) = \inf_{y \in E} \bigl(f(y) + g(x - y)\bigr)$, with the convention $(+\infty) + (-\infty) = +\infty$.

## Why it matters

The stationary paper's weak-growth case regularizes its Hamiltonian by infimal convolution.

## Fidelity

This is the usual definition, as in Ekeland and Témam (1999), Chapter I. It may take the value $-\infty$ even for proper $f$ and $g$; no properness is built in. The convention $(+\infty) + (-\infty) = +\infty$ is Ekeland and Témam's; Lean's own addition on `EReal` gives $-\infty$ there, so the definition makes the convention explicit.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.infConvolution`, in `AnalysisBase.Spec.Convex.Basic`

```lean
AnalysisBase.Convex.infConvolution.{u_1} {E : Type u_1} [AddCommGroup E] (f g : E → EReal) (x : E) :
  EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
