---
type: "definition"
title: "Initial data for Riemann's problem"
summary: "Piecewise-constant initial datum taking the value u_l for x < 0 and u_r for x ≥ 0."
tags: ["pde", "hyperbolic", "conservation-laws", "riemann-problem"]
aliases: []
lean: ["PDEBase.Hyperbolic.riemannInit"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

For real constants $u_l, u_r \in \mathbb{R}$, the **Riemann initial datum** is the function $g : \mathbb{R} \to \mathbb{R}$ defined by
$$
g(x) = \begin{cases}
u_l & \text{if } x < 0, \\
u_r & \text{if } x \ge 0.
\end{cases}
$$

## Why it matters

Riemann's problem is the canonical building block for one-dimensional conservation laws and Godunov-type numerical schemes, modeling a single jump discontinuity at $x = 0$. This definition supplies the initial datum for [[Riemann-Problem-Shock-Solution]] and [[Riemann-Problem-Rarefaction-Solution]].

## Fidelity

This formalizes Evans (2010), §3.4.4, equation (53), printed p. 153. Evans leaves the value at the single point $x = 0$ unspecified (`x < 0` vs `x > 0`), whereas Lean assigns $g(0) = u_r$; because $\{0\}$ has Lebesgue measure zero, this makes no difference in [[Scalar-Conservation-Law-Integral-Solution]].

Vacuity check: total real-valued function defined by a case split on $x < 0$; no derivatives, integrals, or divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.riemannInit`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.riemannInit (u_l u_r x : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
