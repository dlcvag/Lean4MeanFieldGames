---
type: "definition"
title: "The unit vector e($\\theta$)"
summary: "The vector $(\\cos\\theta,\\sin\\theta)$, as a point of the plane and as a vector in $\\mathbb{R}^2$, with the Euclidean inner product on the plane."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.ePlane", "CrowdCollision.dotPlane", "CrowdCollision.unitVec"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $\theta\in\mathbb{R}$, the **unit vector** is $e(\theta):=(\cos\theta,\sin\theta)$. It is written in two ways, one for each place it is used: as a point of the plane $\mathbb{R}\times\mathbb{R}$ (ePlane), where the circle around $x$ is parametrized by $y=x+r\,e(\theta)$ in [[AG-Influx]], and as a function $\{0,1\}\to\mathbb{R}$ (unitVec), the vector on which a $2\times2$ matrix acts in [[AG-Collision-Integral]]. The **Euclidean inner product** on the plane is $a\cdot b:=a_1b_1+a_2b_2$ (dotPlane).

## Why it matters

Both the influx through small circles and the collision integral are integrals over $\theta\in[0,2\pi]$ of expressions in $e(\theta)$.

## Fidelity

Equation `etheta` (`main_lipschitz_final.tex`, l. 390).

- **Plane.** The plane is $\mathbb{R}\times\mathbb{R}$, which carries the sup norm in Mathlib, so the Euclidean inner product is written out (`dotPlane`) and not taken from a norm (CONVENTIONS, "Plane").
- **Two copies.** `ePlane` and `unitVec` are the same vector in two types, as different challenge files use different types. Their agreement is not stated in Lean.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.ePlane`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.ePlane (θ : ℝ) : ℝ × ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
