---
type: "definition"
title: "Partial derivatives on the plane"
summary: "$\\partial_x f$ and $\\partial_y f$ as the Fréchet derivative applied to the unit vectors."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.dx", "CrowdCollision.dy"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $f:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and a point $p$, $\partial_xf(p):=Df(p)(1,0)$ and $\partial_yf(p):=Df(p)(0,1)$, where $Df(p)$ is the Fréchet derivative. Second derivatives are the iterates, for instance $\partial_{xy}f=\partial_x(\partial_yf)$.

## Why it matters

Every differential operator of the paper is written with them: the [[AG-Weak-Gradient|weak gradient]], $TD^2$ in [[AG-TD2-Pairing]], and the BD pairing.

## Fidelity

Notation of the paper, no difference in meaning for smooth functions. Where $f$ is not differentiable, Lean's derivative is $0$; every use is on smooth functions (test functions, polynomials, explicit examples).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.dx`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
