---
type: "theorem"
title: "Collision integral of a traceless matrix (Remark 3.3)"
summary: "For a traceless symmetric $2\\times2$ matrix $I(A)=2\\sqrt{-\\det A}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.collisionIntegral_of_trace_eq_zero"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

If $A$ is a real symmetric $2\times2$ matrix with $\operatorname{tr}A=0$, then $I(A)=2\sqrt{-\det A}$, with the [[AG-Collision-Integral|collision integral]] $I$.

## Why it matters

It is the case of the dense flow $D^\perp\psi$, whose velocity gradient is traceless ([[AG-Dense-Energy-Density]]).

## Proof idea

From [[AG-Collision-Integral-Closed-Form]]: the eigenvalues are $\pm\sqrt{-\det A}$, and the case $\lambda_1\ge0\ge\lambda_2$ gives $2\sqrt{-\lambda_1\lambda_2}$ with the $\arccos$ term multiplied by $\lambda_1+\lambda_2=0$; when $\det A=0$ both eigenvalues vanish and $I=0$.

## Fidelity

Remark 3.3, `rem:traceless_collision_integral` (l. 579–581). None.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.collisionIntegral_of_trace_eq_zero`, in `Papers.AshrafyanGomes2026.CollisionIntegral`

```lean
CrowdCollision.collisionIntegral_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
  (htr : A.trace = 0) : CrowdCollision.collisionIntegral A = 2 * √(-A.det)
```

**Proof record:** [[AG-Traceless-Collision-Integral.proof]]

## Lean dependencies

- [[AG-Collision-Integral]]
<!-- generated:end -->
