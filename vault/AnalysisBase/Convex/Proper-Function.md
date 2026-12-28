---
type: "definition"
title: "Proper function"
summary: "A function with values in the extended reals is proper if it never takes the value minus infinity and is finite somewhere."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.IsProper"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

A function $f : E \to [-\infty, +\infty]$ is **proper** if $f(x) \neq -\infty$ for every $x$ and $f(x) < +\infty$ for some $x$.

## Why it matters

It's the standing hypothesis of convex duality, excluding degenerate functions.

## Fidelity

This is the usual definition, as in Brezis (2011), Section 1.4, and Ekeland and Témam (1999), Chapter I, Definition 2.1. Lean's `EReal` is $[-\infty, +\infty]$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.IsProper`, in `AnalysisBase.Spec.Convex.Basic`

```lean
AnalysisBase.Convex.IsProper.{u_1} {E : Type u_1} (f : E → EReal) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
