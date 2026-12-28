---
type: "definition"
title: "Reflection formula for the wave equation on the half-line"
summary: "Explicit d'Alembert reflection formula for the one-dimensional wave equation on the half-line x ≥ 0 with zero Dirichlet boundary condition at x = 0."
tags: ["pde", "hyperbolic", "wave-equation"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Given functions $g, h : \mathbb{R} \to \mathbb{R}$, the **half-line reflection formula** is the function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ defined by
$$
u(x, t) := \begin{cases}
\dfrac{g(x + t) + g(x - t)}{2} + \dfrac{1}{2}\displaystyle\int_{x - t}^{x + t} h(y)\,dy & \text{if } t \le x, \\[10pt]
\dfrac{g(x + t) - g(t - x)}{2} + \dfrac{1}{2}\displaystyle\int_{t - x}^{x + t} h(y)\,dy & \text{if } x < t.
\end{cases}
$$
The integrals are Lean's interval (Bochner) integrals, so the formula is defined for all $g, h$ and all real $x, t$, and an integral whose integrand is not integrable has the value $0$. For example, with $g = 0$ and $h(y) = 1/\lvert y - 2 \rvert$ for $y \ne 2$, $h(2) = 0$, the value at $x = 2$, $t = 1$ is $0$, although the ordinary integral diverges. The formula agrees with the ordinary integrals when $h$ is continuous on $[0, \infty)$ and $x, t \ge 0$.

## Why it matters

For compatible data, this is the explicit representation of the solution to the one-dimensional wave equation on $[0, \infty) \times [0, \infty)$ with initial data $u(x, 0) = g(x)$, $u_t(x, 0) = h(x)$ and homogeneous Dirichlet boundary condition $u(0, t) = 0$. Compatible data means at least $g(0) = 0$, which makes the two branches take the same value on the ray $x = t$; Evans also assumes $h(0) = 0$, and $g''(0) = 0$ is needed for $C^2$ regularity. Agreement on the ray gives continuity only for regular data: if $g$ is continuous on $[0, \infty)$, $h$ is locally integrable on $[0, \infty)$ and $g(0) = 0$, then $u$ is continuous on $[0, \infty) \times [0, \infty)$, since each branch is continuous on its closed sector and they agree where the sectors meet. Without continuity of $g$ this fails even when $g(0) = 0$: for $h \equiv 0$, $g = 1$ on $(0, \infty)$ and $g = 0$ on $(-\infty, 0]$, at $t = 1$ the formula is $1$ for $x > 1$, $1/2$ at $x = 1$, and $0$ for $0 < x < 1$. For incompatible data the formula is still defined but is not a continuous solution: for $g \equiv 1$, $h \equiv 0$ it gives $u = 1$ for $t \le x$ and $u = 0$ for $x < t$. Its regularity, PDE, boundary, and initial-value properties are proved in [[Wave-Half-Line-Regularity]], [[Wave-Half-Line-Equation]], [[Wave-Half-Line-Boundary]], [[Wave-Half-Line-Initial-Value]], and [[Wave-Half-Line-Initial-Velocity]].

## Fidelity

This formalizes Evans (2010), §2.4.1 ("A reflection method"), formula (10), printed p. 69. Evans writes the formula for $x \ge 0$, $t \ge 0$, with the first branch on $x \ge t \ge 0$ and the second on $0 \le x \le t$, the two overlapping on the ray $x = t$, where they agree because Evans assumes $g(0) = 0$. Lean uses `if t ≤ x`, so the first branch is taken on the ray, and the formula is defined on all of $\mathbb{R} \times \mathbb{R}$; values outside $x, t \ge 0$ are a total extension that is not part of the source. Lean's definition does not assume $g(0) = 0$ or any regularity of $g$ and $h$: those are hypotheses of the theorems that use it.

Vacuity check: when $h$ is continuous on $[0, \infty)$ and $x, t \ge 0$, [[Wave-Half-Line-Integrable]] guarantees that both interval integrals are genuinely integrable and never default to zero. No derivatives or variable divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.waveHalfLine`, in `PDEBase.Spec.Hyperbolic.Wave`

```lean
PDEBase.Hyperbolic.waveHalfLine (g h : ℝ → ℝ) (x t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
