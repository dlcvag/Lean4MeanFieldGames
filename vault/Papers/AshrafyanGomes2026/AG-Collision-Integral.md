---
type: "definition"
title: "The collision integral I(A)"
summary: "The integral over the circle of the negative part of the quadratic form of a $2\\times2$ matrix."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.collisionIntegral"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For a real $2\times2$ matrix $A$, the **collision integral** is
$$I(A):=\int_0^{2\pi}\bigl(e(\theta)^{\top}A\,e(\theta)\bigr)^{-}\,d\theta,\qquad a^-=\max\{-a,0\},$$
with [[AG-Unit-Vector|$e(\theta)$]] as a vector of $\mathbb{R}^2$.

## Why it matters

It is the local collision intensity of a flow with velocity gradient $A$ (up to $m^2/\pi$). Its closed form is [[AG-Collision-Integral-Closed-Form]], and for the symmetric velocity gradient of a stream function it is $|TD^2\psi|$ ([[AG-Dense-Energy-Density]]).

## Fidelity

Line 513 (`prop:collision_integral`). The definition is for every matrix; the paper assumes $A$ symmetric. The theorems assume it where the paper does. For a non-symmetric $A$, $e^\top Ae=e^\top\operatorname{sym}(A)e$, so $I(A)=I(\operatorname{sym}A)$; this is not stated in Lean.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.collisionIntegral`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.collisionIntegral (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
