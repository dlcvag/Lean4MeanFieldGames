---
type: "definition"
title: "Duhamel formula for the one-dimensional wave equation"
summary: "Explicit double-integral representation u(x, t) = (1/2) ∫₀ᵗ ∫_{x-(t-s)}^{x+(t-s)} f(y, s) dy ds for the forced 1D wave equation with zero initial data."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Given a source function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, **Duhamel's formula for the one-dimensional wave equation** is the function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ defined by
$$
u(x, t) := \frac{1}{2} \int_0^t \int_{x - (t - s)}^{x + (t - s)} f(y, s)\,dy\,ds.
$$
The integrals are Lean's interval (Bochner) integrals, so the formula is defined for every source $f$ and every real $t$: an integral whose integrand is not integrable has the value $0$. For example, with $f(y, s) = 1/\lvert y \rvert$ for $y \ne 0$ and $f(0, s) = 0$, the value at $x = 0$, $t = 1$ is $0$, although the ordinary integral diverges. The formula agrees with the ordinary double integral when $f$ is continuous on $\mathbb{R} \times [0, \infty)$ and $t \ge 0$, which is the regime of the source.

## Why it matters

This integrates the source $f$ over the backward light cone $\{(y, s) : 0 \le s \le t,\; \lvert y - x \rvert \le t - s\}$. Continuity of $f$ on $\mathbb{R} \times [0, \infty)$ is enough for the integrals to be ordinary ones ([[Wave-Duhamel-Integrable-1D]]), but not for a classical solution: for $f(y, s) = \lvert y + s \rvert$, $u_{xx}(-1, 1)$ does not exist. When $f \in C^1(\mathbb{R} \times [0, \infty))$, the formula is $C^2$ on $\mathbb{R} \times [0, \infty)$ and solves $u_{tt} - u_{xx} = f$ for $t > 0$ with zero initial data $u(x, 0) = u_t(x, 0) = 0$ ([[Wave-Duhamel-Regularity-1D]], [[Wave-Duhamel-Equation-1D]], [[Wave-Duhamel-Initial-Value-1D]], [[Wave-Duhamel-Initial-Velocity-1D]]). By superposition with d'Alembert's formula, it gives the general solution to the forced 1D Cauchy problem.

## Fidelity

This formalizes Evans (2010), §2.4.2, formula (41) and Example (i), printed p. 81, obtained by substituting d'Alembert's formula into Duhamel's principle for $n = 1$. Evans gives it as the forced response for time $t \ge 0$ and does not assert it for an arbitrary $f$; the Lean definition is total on all $f$ and all real $t$ with the zero value for non-integrable integrands stated above, and that extension is not part of the source.

Vacuity check: when $f$ is continuous on $\mathbb{R} \times [0, \infty)$ and $t \ge 0$, [[Wave-Duhamel-Integrable-1D]] certifies that both the inner spatial integral and outer time integral are genuinely interval-integrable and never default to zero. No derivatives or variable divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.waveDuhamel`, in `PDEBase.Spec.Hyperbolic.Wave`

```lean
PDEBase.Hyperbolic.waveDuhamel (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
