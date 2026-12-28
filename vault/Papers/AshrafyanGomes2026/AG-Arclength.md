---
type: "definition"
title: "Arclength on the plane"
summary: "The one-dimensional Hausdorff measure of the Euclidean plane, which on a rectifiable curve is its length measure."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.arclength"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

**Arclength** is the measure $ds=\mathcal H^1$ on the [[AG-Plane|Euclidean plane]]: the one-dimensional Hausdorff measure for the Euclidean distance, normalized so that a segment of length $\ell$ has measure $\ell$. It is the library's surface Hausdorff measure of dimension $1$ in the plane, whose normalizing factor $\omega_1/2$ equals $1$.

**Where it has its meaning, and what Lean gives outside it.** On a rectifiable curve, for instance the boundary of a set with Lipschitz boundary ([[AG-Lipschitz-Boundary]]), it is the length measure, and this is the $ds$ of the paper. It is a measure on every subset of the plane. On a set of Hausdorff dimension above $1$ it is infinite, and on a set of dimension below $1$ it is $0$; no such set is meant, and the notion of "arclength-almost every point" is used here only on the frontier of a set with Lipschitz boundary, in [[AG-Outward-Normal]] and [[AG-Smooth-Optimality]]. It is not the Lebesgue measure of the plane, which has $\mathcal H^1$-measure $\infty$ on every set of positive area.

## Why it matters

It is the measure in the boundary integrals and in the "almost everywhere on $\Gamma$" of Proposition 5.8.

## Fidelity

Proposition 5.8, `prop:dense_smooth_optimality`, lines 1942–2047: $ds$ on $\Gamma$. The paper does not name the measure; the Lean reads it as $\mathcal H^1$ for the Euclidean norm, not the supremum norm of $\mathbb{R}\times\mathbb{R}$, so the set is moved to the plane first ([[AG-Plane]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.arclength`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.arclength : MeasureTheory.Measure CrowdCollision.Plane
```

## Lean dependencies

- [[AG-Plane]]
<!-- generated:end -->
