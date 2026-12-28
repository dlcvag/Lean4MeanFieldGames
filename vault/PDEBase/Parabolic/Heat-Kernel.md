---
type: "definition"
title: "Heat kernel"
summary: "The fundamental solution of the heat equation on ℝⁿ, Φ(x, t) = (4πt)^(−n/2) exp(−|x|²/(4t)) for t > 0."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatKernel"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and equip $\mathbb{R}^n$ with the Euclidean norm. The **heat kernel**, or fundamental solution of the heat equation, is the function $\Phi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ given by
$$
\Phi(x, t) := (4 \pi t)^{-n/2} \exp\Bigl( -\frac{\lvert x \rvert^2}{4t} \Bigr),
$$
which is meaningful for $t > 0$.

## Why it matters

The heat kernel solves the heat equation for $t > 0$ and has integral $1$ in $x$ ([[Heat-Kernel-Smoothness-And-PDE]]). Convolution with it solves the initial value problem ([[Heat-Cauchy-Convolution]]) and, through Duhamel's principle, the nonhomogeneous problem ([[Heat-Duhamel-Formula]]).

## Proof idea

This is a definition.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §2.3.1, definition of the fundamental solution, where $\Phi(x, t) = 0$ for $t < 0$.

The Lean formula is used for every $t$: the power $(4\pi t)^{-n/2}$ is a real power, whose value for $t \le 0$ follows Lean's conventions, so $\Phi$ is not $0$ for $t < 0$ as in the book. Every theorem that uses the heat kernel evaluates it at $t > 0$ only. The definition was moved unchanged from `PDEBase.Parabolic.HeatKernel` to `PDEBase.Spec.Parabolic.Heat` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.heatKernel`, in `PDEBase.Spec.Parabolic.Heat`

```lean
PDEBase.Parabolic.heatKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
