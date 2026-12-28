---
type: "definition"
title: "Action of a velocity"
summary: "The action of the velocity omega from x over [0, T] is the integral from 0 to T of L(gamma(s), omega(s)), with gamma the path of omega from x."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.lagAction"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $T \in \mathbb{R}$, $x \in \mathbb{R}^n$ and $\omega : \mathbb{R} \to \mathbb{R}^n$, the **action** of $\omega$ from $x$ is
$$
A_T(x, \omega) = \int_0^T L(\gamma(s), \omega(s))\, ds, \qquad \gamma(s) = x + \int_0^s \omega,
$$
with $\gamma$ the path of [[Velocity-Path]].

## Why it matters

It is the functional minimized in Appendix D: its infimum over paths ending at $x_1$, plus an initial cost, is the value function of the Cauchy problem.

## Behaviour

For an admissible velocity in $L^2(0, T)$ and a [[Periodic-Tonelli-Lagrangian]], the integrand is integrable (by the quadratic bounds), so the integral is the true action. Otherwise it is Mathlib's interval integral, $0$ for a non-integrable integrand; every theorem assumes the velocity admissible and $L$ Tonelli.

## Fidelity

Tran (2021), Appendix D, `appendix-minimizers.tex`, lines 38–43 (the action $\int_0^T L(\gamma, \gamma')\,ds$). Moved unchanged from `PDEBase.Control.PeriodicActionCompactness` to `PDEBase.Spec.Control.PeriodicTonelli` on 11 December 2026 (`docs/SPEC_CHANGES.md`). The path is in $\mathbb{R}^n$, a lift of the book's torus path; by periodicity of $L$ in the position, the action of a lift is the action on the torus.

Vacuity check: the junk value of the integral is discussed above and is excluded by the hypotheses of every theorem.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.lagAction`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.lagAction {n : ℕ} (L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ) (T : ℝ)
  (x : PDEBase.Control.Euc n) (ω : ℝ → PDEBase.Control.Euc n) : ℝ
```

## Lean dependencies

- [[Velocity-Path]]
<!-- generated:end -->
