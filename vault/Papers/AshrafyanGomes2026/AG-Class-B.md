---
type: "definition"
title: "The relaxed class $\\mathcal{B}$ and its energy $\\mathcal{J}$"
summary: "Stream functions in $W^{1,1}$ with $TD^2\\psi$ of finite total variation and a prescribed trace, and the energy $\\pi^{-1}|TD^2\\psi|(\\Omega)$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.classB", "CrowdCollision.energyB"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

$\mathcal B$ is the set of $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]] with $|TD^2\psi|(\Omega)< \infty$ ([[AG-TD2-Variation]]) and $\psi-\psi_b\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]]. The **relaxed energy** is $\mathcal J[\psi]:=\pi^{-1}|TD^2\psi|(\Omega)\in[0,\infty]$.

## Why it matters

It is the relaxation of [[AG-Class-A]], which contains the minimizers in the direct method. For polynomial liftings its minimizers are in [[AG-Zero-Energy-Minimizers]].

## Fidelity

Equation `eq:relaxed_class_B`. The paper says "$TD^2\psi$ is a finite vector measure"; this is read as $|TD^2\psi|(\Omega)<\infty$ (CONVENTIONS, "`|TD²ψ|(Ω)`"), equivalent by the Riesz representation theorem, which is not stated. $\mathcal J$ takes values in $[0,\infty]$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.classB`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.classB (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
