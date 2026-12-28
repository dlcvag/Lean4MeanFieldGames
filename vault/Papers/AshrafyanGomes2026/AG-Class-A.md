---
type: "definition"
title: "The admissible class $\\mathcal{A}$ and its energy J"
summary: "Stream functions in $W^{1,1}$ with $TD^2\\psi\\in L^1$ and a prescribed trace, and the energy $\\pi^{-1}\\int|TD^2\\psi|$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.classA", "CrowdCollision.energyA"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi_b$ be a lifting of the boundary data. $\mathcal A$ is the set of $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]] such that $TD^2\psi\in L^1(\Omega;\mathbb{R}^2)$ ([[AG-TD2-Density]]) and $\psi-\psi_b\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]]. The **energy** of $\psi\in\mathcal A$ is
$$J[\psi]:=\frac1\pi\int_\Omega|(g_1,g_2)|,$$
with $(g_1,g_2)$ a density of $TD^2\psi$, in the Euclidean norm; the value does not depend on the choice of density.

## Why it matters

It is the unrelaxed minimization problem of the paper. The minimizers when $\psi_b$ is a polynomial are in [[AG-Zero-Energy-Minimizers]]; its invariance under normalization is [[AG-Normalization-Invariance]].

## Fidelity

Equation `eq:unrelaxed_class_A` and $J$ of `eq:dense_energy_TD2`.

- **Boundary data.** The paper gives the flux $j$ and a lifting through Assumption A3; the Lean takes $\psi_b$ as the datum, and A2 and A3 become hypotheses on $\psi_b$ and $\Omega$ (CONVENTIONS, "Boundary data"). Here no hypothesis on $\psi_b$ is imposed in the definition.
- **Choice of density.** `energyA` picks a density with `Classical.choose`; any two agree a.e., so the integral is the same. It is $0$ when no density exists, a value that is never used since it only occurs outside $\mathcal A$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.classA`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.classA (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
