---
type: "definition"
title: "The pairing of TD$^2$$\\psi$ with a test field"
summary: "The distributional action of $TD^2\\psi$ on a pair of test functions."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TD2Pairing"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi$ be locally integrable on $\Omega$ and let $\Phi_1,\Phi_2$ be [[AG-Test-Function|test functions]] on $\Omega$. The **pairing** of $TD^2\psi$ with $\Phi=(\Phi_1,\Phi_2)$ is
$$\langle TD^2\psi,\Phi\rangle:=\int_\Omega\psi\,\bigl(2\,\partial_{xy}\Phi_1+(\partial_{xx}-\partial_{yy})\Phi_2\bigr),$$
whose integrand is integrable; this is the action on $\Phi$ of the distribution $TD^2\psi$. For $\psi\in C^2$, integrating by parts twice gives $\int_\Omega TD^2\psi\cdot\Phi$ with $TD^2\psi=(2\psi_{xy},\psi_{xx}-\psi_{yy})$.

The definition is total: for any $\psi$ and any functions $\Phi_1,\Phi_2$ it is the same expression, with the convention that the integral of a function that is not integrable is $0$. Outside the setting above that value is only this convention, and not a distributional pairing.

## Why it matters

It defines [[AG-TD2-Density]] and [[AG-TD2-Variation]], hence the classes [[AG-Class-A]] and [[AG-Class-B]].

## Fidelity

Line 1112, where $\psi\in W^{1,1}(\Omega)$ and $\Phi\in C_c^\infty(\Omega;\mathbb{R}^2)$. The Lean takes any $\psi,\Phi_1,\Phi_2$, and Lean's integral of a function that is not integrable is $0$: for $\psi=|z|^{-2}$ on the unit disk and a test field with $2\partial_{xy}\Phi_1+(\partial_{xx}-\partial_{yy})\Phi_2=1$ near $0$, the value is $0$. Every result that uses the pairing has $\psi\in W^{1,1}(\Omega)$ and test functions $\Phi_i$: the classes [[AG-Class-A]] and [[AG-Class-B]], [[AG-BD-Norm-Identity]], [[AG-Normalization-Invariance]].

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TD2Pairing`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TD2Pairing (Ω : Set (ℝ × ℝ)) (ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
