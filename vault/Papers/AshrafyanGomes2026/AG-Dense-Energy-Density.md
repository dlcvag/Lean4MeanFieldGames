---
type: "theorem"
title: "Pointwise energy identities for the dense flow (Section 4.2)"
summary: "The symmetric velocity gradient of $D^\\perp\\psi$ has eigenvalues $\\pm|TD^2\\psi|/2$, collision integral $|TD^2\\psi|$ and Frobenius norm $|TD^2\\psi|/\\sqrt2$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.charpoly_symVelGrad", "CrowdCollision.collisionIntegral_symVelGrad", "CrowdCollision.sum_sq_symVelGrad"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For real numbers $h_{11},h_{12},h_{22}$ (the second derivatives $\psi_{xx},\psi_{xy},\psi_{yy}$), let $A=A[\psi]$ be the [[AG-Symmetric-Velocity-Gradient|symmetric velocity gradient]] and $|TD^2\psi|=\sqrt{4h_{12}^2+(h_{11}-h_{22})^2}$. Then:
- the characteristic polynomial of $A$ is $(X-\lambda)(X+\lambda)$ with $\lambda=\sqrt{h_{12}^2+(h_{11}-h_{22})^2/4}=|TD^2\psi|/2$;
- $I(A)=|TD^2\psi|$, for the [[AG-Collision-Integral|collision integral]];
- the sum of the squares of the entries of $A$ is $|TD^2\psi|^2/2$, that is $|A|_F=|TD^2\psi|/\sqrt2$.

## Why it matters

It gives the dense energy $J[\psi]=\pi^{-1}\int|TD^2\psi|=\frac{\sqrt2}{\pi}\int|E(D^\perp\psi)|$ (equations (4.3)–(4.6)), which is the definition of [[AG-Class-A]] and the identity behind [[AG-BD-Norm-Identity]].

## Proof idea

A direct computation of the characteristic polynomial (trace $0$, determinant $-\lambda^2$), then [[AG-Traceless-Collision-Integral]] with $2\sqrt{-\det A}=2\lambda$, and a sum of four squares.

## Fidelity

Equations `eq:dense_energy_*` (l. 641–725), lines 664, 679, 714 and 919. The identities are pointwise, for numbers; the identities for a stream function, and their integrals, are [[AG-Dense-Energy-Reduction]]. The paper's $A[\psi]$ uses the same entries. None.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.charpoly_symVelGrad`, in `Papers.AshrafyanGomes2026.CollisionIntegral`

```lean
CrowdCollision.charpoly_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
  (CrowdCollision.symVelGrad h₁₁ h₁₂ h₂₂).charpoly =
    (Polynomial.X - Polynomial.C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) *
      (Polynomial.X + Polynomial.C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4))
```

**Proof record:** [[AG-Dense-Energy-Density.proof]]

## Lean dependencies

- [[AG-Collision-Integral]]
- [[AG-Symmetric-Velocity-Gradient]]
<!-- generated:end -->
