---
type: "definition"
title: "The outward normal of a Lipschitz boundary"
summary: "The unit normal $(-1,\\varphi')/\\sqrt{1+\\varphi'^2}$ of a Lipschitz graph chart, rotated back, and the measurable fields that agree with it almost everywhere on the boundary."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.chartNormal", "CrowdCollision.IsOutwardNormal"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Work in the [[AG-Plane|Euclidean plane]]. For a rigid motion $e$ of the plane with linear part $E$ and a function $\varphi:\mathbb{R}\to\mathbb{R}$, the **chart normal** at a point $y$ is
$$\nu_{e,\varphi}(y)=E^{-1}\Bigl(\frac{(-1,\ \varphi'(s))}{\sqrt{1+\varphi'(s)^2}}\Bigr),\qquad s=(e\,y)_2 .$$

Let $\Omega\subseteq\mathbb{R}^2$ with boundary $\Gamma=\partial\Omega$ taken in the plane. A map $\nu$ from the plane to itself is an **outward unit normal** of $\Omega$ if
- $\nu$ is measurable;
- for every rigid motion $e$, every Lipschitz $\varphi$, every $r>0$ and every point $x$ such that $e(\Omega\cap B_r(x))=\{y:\varphi(y_2)\lt y_1\}\cap e(B_r(x))$ (a chart as in [[AG-Lipschitz-Boundary]]), one has $\nu=\nu_{e,\varphi}$ at almost every point of $\Gamma\cap B_r(x)$ for arclength ([[AG-Arclength]]).

The definition is the library's outward normal, written for the plane.

**Where it has its meaning, and what Lean gives outside it.** For a Lipschitz function $\varphi$, Rademacher's theorem gives that $\varphi$ is differentiable almost everywhere, so $\varphi'(s)$ is the classical derivative off a null set of $s$. In Lean the derivative of a function that is not differentiable at $s$ is $0$, so there $\nu_{e,\varphi}=E^{-1}(-1,0)$. Those $s$ form a null set, and the points of the chart over it form a null set for arclength on the graph, since the graph of a Lipschitz function is a bi-Lipschitz image of the line. The normal is therefore determined, up to an arclength-null set, only where the chart exists. Where $\Omega$ has no chart near a boundary point, $\nu$ is not constrained there. The condition is a predicate on every set $\Omega$, and for $\Gamma=\emptyset$ it holds for every measurable $\nu$. If $\Omega$ has a Lipschitz boundary, two outward normals agree arclength-almost everywhere on $\Gamma$ (the charts overlap consistently), which is the sense in which the paper's $\nu$ is unique.

## Why it matters

The natural boundary condition of [[AG-Smooth-Optimality]] is stated for $\nu$.

## Fidelity

Proposition 5.8, `prop:dense_smooth_optimality`, lines 1942–1962, where $\nu=(\nu_1,\nu_2)$ is the outer normal of $\Gamma$ and the boundary condition is asked a.e. The paper does not define the normal; the Lean takes the one given by Lipschitz graph charts, with the domain on the side $y_1\gt\varphi(y_2)$ and $\nu$ pointing out of it, the sign $-1$ in the first slot.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.chartNormal`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.chartNormal (e : CrowdCollision.Plane ≃ᵃⁱ[ℝ] CrowdCollision.Plane) (φ : ℝ → ℝ)
  (y : CrowdCollision.Plane) : CrowdCollision.Plane
```

## Lean dependencies

- [[AG-Plane]]
<!-- generated:end -->
