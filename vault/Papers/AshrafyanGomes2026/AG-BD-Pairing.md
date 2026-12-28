---
type: "definition"
title: "The pairing of the symmetric gradient with a symmetric field"
summary: "$-\\int w\\cdot\\operatorname{div}\\Sigma$ for a symmetric test matrix field."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.symGradPairing"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $w=(w_1,w_2)$ be locally integrable on $\Omega$, and let $\Sigma=\begin{pmatrix}\sigma_{11}&\sigma_{12}\\ \sigma_{12}&\sigma_{22}\end{pmatrix}$ be a symmetric field of [[AG-Test-Function|test functions]] $\sigma_{11},\sigma_{12},\sigma_{22}$ on $\Omega$. The **pairing** is
$$\langle Ew,\Sigma\rangle:=-\int_\Omega\bigl(w_1(\partial_x\sigma_{11}+\partial_y\sigma_{12})+w_2(\partial_x\sigma_{12}+\partial_y\sigma_{22})\bigr),$$
that is $-\int w\cdot\operatorname{div}\Sigma$, whose integrand is integrable; it is the action on $\Sigma$ of the distribution $Ew=\tfrac12(Dw+Dw^\top)$.

The definition is total: for any $w$ and any functions $\sigma_{ij}$ it is the same expression, with the convention that the integral of a function that is not integrable is $0$. Outside the setting above that value is only this convention, and not a distributional pairing.

## Why it matters

It defines [[AG-BD-Variation]] and [[AG-BD-Norm]].

## Fidelity

Line 409, where $w\in L^1(\Omega;\mathbb{R}^2)$ and $\Sigma\in C_c^\infty(\Omega;\mathbb{R}^{2\times2}_{\mathrm{sym}})$. The field is given by three functions, with the symmetry built in. The Lean takes any $w$ and $\sigma_{ij}$, and Lean's integral of a function that is not integrable is $0$; without compact support the expression is not the action of $Ew$ either (for $w=(1,0)$ and $\sigma_{11}=x$ it is $-|\Omega|$). The only use is [[AG-BD-Variation]], whose supremum runs over test functions.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.symGradPairing`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.symGradPairing (Ω : Set (ℝ × ℝ)) (w₁ w₂ σ₁₁ σ₁₂ σ₂₂ : ℝ × ℝ → ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
