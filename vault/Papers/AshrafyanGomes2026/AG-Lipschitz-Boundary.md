---
type: "definition"
title: "A set with Lipschitz boundary"
summary: "Near every boundary point the set is, after a rigid motion, the region above the graph of a Lipschitz function."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.HasLipschitzBoundary"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ and identify it with a subset of the [[AG-Plane|Euclidean plane]]. $\Omega$ has a **Lipschitz boundary** if for every point $x$ of its topological boundary $\partial\Omega$ there are a rigid motion $e$ of the plane (an affine isometry onto itself), a Lipschitz function $\varphi:\mathbb{R}\to\mathbb{R}$ and a radius $r>0$ such that
$$e\bigl(\Omega\cap B_r(x)\bigr)=\{y\in\mathbb{R}^2:\ \varphi(y_2)\lt y_1\}\cap e\bigl(B_r(x)\bigr),$$
with $B_r(x)$ the open Euclidean ball. The definition is that of the library's Lipschitz boundary, written for the plane.

The definition is a predicate on every set $\Omega$, with no assumption that $\Omega$ is open or bounded. If $\partial\Omega=\emptyset$, that is for $\Omega=\emptyset$ and $\Omega=\mathbb{R}^2$, it holds vacuously. For a set that is not open the displayed equality still has a meaning, but then it is not the usual notion of a Lipschitz domain, and a result that uses it asks that $\Omega$ be open as well.

## Why it matters

It is the geometric part of Assumption A2, collected in [[AG-Dense-Assumptions]], and the hypothesis of [[AG-Coercivity]].

## Fidelity

Assumption A2, `ass:dense_boundary`, line 612, where $\Omega$ is a bounded, simply connected Lipschitz domain. The paper does not define a Lipschitz boundary; the Lean uses the standard local-graph definition, with the graph over the second coordinate and the domain on the side $y_1\gt\varphi(y_2)$, after a rigid motion (the library's definition, `AnalysisBase.Domains.HasLipschitzBoundary`, in the plane). Boundedness, connectedness and simple connectivity are separate conditions in [[AG-Dense-Assumptions]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.HasLipschitzBoundary`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.HasLipschitzBoundary (Ω : Set (ℝ × ℝ)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
