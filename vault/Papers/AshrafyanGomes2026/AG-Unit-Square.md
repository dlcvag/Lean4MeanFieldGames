---
type: "definition"
title: "The unit square and the family $\\psi$_a"
summary: "The open square $(0,1)^2$ and $\\psi_a=xy+a\\sin(\\pi x)\\sin(\\pi y)$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.unitSquare", "CrowdCollision.squareFamily"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

$\Omega=(0,1)\times(0,1)$ (unitSquare), and for $a\in\mathbb{R}$, $\psi_a(x,y):=xy+a\sin(\pi x)\sin(\pi y)$ (squareFamily), which has the trace $xy$ on $\partial\Omega$ for every $a$, as $\sin(\pi x)\sin(\pi y)$ vanishes there.

## Why it matters

It is the family of equal-energy competitors in [[AG-Square-Nonuniqueness]].

## Fidelity

Section 6.3, equation `eq:psi_a_nonunique` (l. 2406ff). None. The trace is not defined in Lean here; $\psi_a-xy=a\sin(\pi x)\sin(\pi y)$ is smooth and vanishes on the boundary.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.unitSquare`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.unitSquare : Set (ℝ × ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
