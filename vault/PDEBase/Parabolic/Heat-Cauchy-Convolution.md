---
type: "definition"
title: "Heat-kernel convolution"
summary: "The spatial convolution of an initial datum with the fundamental solution of the heat equation."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatCauchy"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $g : \mathbb{R}^n \to \mathbb{R}$. The **heat-kernel convolution** of $g$ is the function $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ defined by
$$
u(x, t) = \int_{\mathbb{R}^n} \Phi(x - y, t)\, g(y)\, dy,
$$
where $\Phi(z, t) = (4\pi t)^{-n/2} \exp(-\lvert z \rvert^2 / (4t))$ is the fundamental solution of the heat equation and the integral is taken with respect to Lebesgue measure on $\mathbb{R}^n$.

The source uses this formula for $t>0$ and for $g$ such that the integral converges. Here the integral is Lebesgue's when $y\mapsto\Phi(x-y,t)\,g(y)$ is integrable, and is $0$ by Lean's convention when it is not. For $t\le0$ the formula has no meaning in the source, and the value it takes follows Lean's conventions for real powers and division by $0$.

## Why it matters

It is the representation formula for the solution of the homogeneous Cauchy problem for the heat equation on $\mathbb{R}^n \times (0, \infty)$ established in [[Heat-Cauchy-Initial-Value-Problem]].

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd edition, §2.3.1, formula (5), printed p. 47. Evans defines the convolution for $x \in \mathbb{R}^n$ and $t > 0$ (implicitly $n \ge 1$), whereas Lean defines `PDEBase.Parabolic.heatCauchy` as a total function on $\mathbb{R}^n \times \mathbb{R}$ for every $n \in \mathbb{N}$ using Mathlib's Bochner integral. Where $t \le 0$ or the integrand is not integrable, the definition returns Mathlib's total-function values (`0` when non-integrable); theorems using it restrict to $t > 0$ and explicitly prove integrability (`heatCauchy_integrable`).

`PDEBase.Parabolic.heatCauchy` currently lives in `lean/PDEBase/Parabolic/HeatCauchy.lean` (outside `Spec/` and `Interface/`), and `PDEBase.Parabolic.heatKernel` lives in `lean/PDEBase/Parabolic/HeatKernel.lean` (outside `Spec/` and `Interface/`, with no vault note yet).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.heatCauchy`, in `PDEBase.Spec.Parabolic.Heat`

```lean
PDEBase.Parabolic.heatCauchy {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
  (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
