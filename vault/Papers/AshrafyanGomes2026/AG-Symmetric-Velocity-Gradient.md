---
type: "definition"
title: "The symmetric velocity gradient A[$\\psi$]"
summary: "The matrix of the symmetric gradient of $D^\\perp\\psi$, written in the second derivatives of $\\psi$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.symVelGrad"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For reals $h_{11},h_{12},h_{22}$ (to be read as $\psi_{xx},\psi_{xy},\psi_{yy}$), put
$$A[\psi]:=\begin{pmatrix}\psi_{xy} & (\psi_{yy}-\psi_{xx})/2\\ (\psi_{yy}-\psi_{xx})/2 & -\psi_{xy}\end{pmatrix},$$
which is the symmetric part of the gradient of the divergence-free field $D^\perp\psi=(\psi_y,-\psi_x)$.

## Why it matters

It connects the [[AG-Collision-Integral|collision integral]] to the operator $TD^2$ in [[AG-Dense-Energy-Density]] and the BD norm in [[AG-BD-Norm-Identity]].

## Fidelity

Line 652. The Lean takes the three second derivatives as real numbers, not the function $\psi$; it is evaluated at a point by the caller.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.symVelGrad`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
