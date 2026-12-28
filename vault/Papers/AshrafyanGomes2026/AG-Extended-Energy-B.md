---
type: "definition"
title: "The extension $\\overline{\\mathcal J}$ of $\\mathcal J$ by $+\\infty$"
summary: "$\\mathcal J[\\psi]$ on $\\mathcal B$ and $+\\infty$ elsewhere."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.extEnergyB"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi_b$ be a lifting. For $\psi:\mathbb{R}^2\to\mathbb{R}$ put
$$\overline{\mathcal J}[\psi]:=\begin{cases}\mathcal J[\psi]=\pi^{-1}|TD^2\psi|(\Omega),&\psi\in\mathcal B,\\ +\infty,&\psi\notin\mathcal B,\end{cases}$$
with [[AG-Class-B|$\mathcal B$ and $\mathcal J$]]. Its values are in $[0,\infty]$. The definition is for every function $\psi$; off $\mathcal B$ the value $+\infty$ is a convention, not an energy.

## Why it matters

It is the right side of [[AG-Relaxation-Identity]].

## Fidelity

The display after `eq:J_rel_definition` (line 1683), with $\mathcal B$ as in [[AG-Class-B]]. No difference, except that the paper restricts attention to $\psi\in W^{1,1}(\Omega)$ while the Lean definition is for all functions, which is harmless because $\mathcal B\subseteq W^{1,1}(\Omega)$ by definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.extEnergyB`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.extEnergyB (Ω : Set (ℝ × ℝ)) (ψb ψ : ℝ × ℝ → ℝ) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
