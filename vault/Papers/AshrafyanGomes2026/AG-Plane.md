---
type: "definition"
title: "The Euclidean plane and the embedding of $\\mathbb{R}\\times\\mathbb{R}$"
summary: "The plane $\\mathbb{R}^2$ with its Euclidean norm, the value space of vector measures, and the map from pairs of reals into it."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.Plane", "CrowdCollision.toPlane"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

**Plane** is the Euclidean space $\mathbb{R}^2$ with the norm $|(a,b)|=\sqrt{a^2+b^2}$. The map $\iota$ sends a pair $p=(x,y)\in\mathbb{R}\times\mathbb{R}$ to the point $(x,y)$ of that space. Both are defined for every pair of reals, with no restriction.

Everything else in the paper package works on $\mathbb{R}\times\mathbb{R}$, whose Lean norm is the supremum norm. The Euclidean space is used only where a Euclidean norm is needed that the pair type does not carry: the values of a vector measure ([[AG-TD2-Measure]]) and the balls and rigid motions in [[AG-Lipschitz-Boundary]].

## Why it matters

It lets the definitions of Section 5 say "vector measure with values in $\mathbb{R}^2$" and "rigid motion of the plane" with the Euclidean norm, as the paper does.

## Fidelity

The paper writes $\mathbb{R}^2$ throughout and uses the Euclidean norm. The package reads the plane as the pair type for functions and points (CONVENTIONS, "Plane") and as the Euclidean space where a measure or an isometry is involved; $\iota$ is the identification of the two. There is no difference of content.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.Plane`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.Plane : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
