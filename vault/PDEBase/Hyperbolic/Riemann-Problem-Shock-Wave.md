---
type: "definition"
title: "Shock wave for Riemann's problem"
summary: "Piecewise-constant traveling shock wave equal to u_l for x / t < σ and u_r for x / t ≥ σ, where σ = (F(u_l) - F(u_r)) / (u_l - u_r)."
tags: ["pde", "hyperbolic", "conservation-laws", "riemann-problem"]
aliases: []
lean: ["PDEBase.Hyperbolic.riemannShock"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

For a flux function $F : \mathbb{R} \to \mathbb{R}$ and states $u_l, u_r \in \mathbb{R}$, the **Riemann shock wave** is the function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ defined by
$$
u(x, t) = \begin{cases}
u_l & \text{if } \dfrac{x}{t} < \dfrac{F(u_l) - F(u_r)}{u_l - u_r}, \\[6pt]
u_r & \text{otherwise.}
\end{cases}
$$

Here division by zero is the Lean convention, $a / 0 = 0$, so $u$ is defined for every real $t$ and all states $u_l, u_r$: at $t = 0$ the quotient $x/t$ is read as $0$, and for $u_l = u_r$ the speed $\sigma$ is read as $0$. For $t > 0$ and $u_l \ne u_r$ both quotients are ordinary. The source defines the wave only for $t > 0$ and $u_l > u_r$; the values at $t = 0$ and at $u_l = u_r$ are this convention's extension, not part of the source. For example, with $F(s) = s^2/2$, $u_l = 1$ and $u_r = 0$, the value at $t = 0$ is $u_l$ for every $x$, because $0 < 1/2$.

## Why it matters

When the flux $F$ is uniformly convex and $u_l > u_r$, this explicit traveling discontinuity is the entropy integral solution of Riemann's problem, as proved in [[Riemann-Problem-Shock-Solution]].

## Fidelity

This formalizes Evans (2010), §3.4.4, equations (54)–(55), printed pp. 153–154. Evans writes the formula for $t > 0$ and $u_l > u_r$ and leaves the shock line $x / t = \sigma$ unspecified; Lean defines a total function on $\mathbb{R} \times \mathbb{R}$ assigning $u_r$ on the shock line $x / t = \sigma$.

Vacuity check: the definition itself is total on $\mathbb{R} \times \mathbb{R}$ and uses division by $t$ and by $u_l - u_r$, which would evaluate to $0$ in Lean if $t = 0$ or $u_l = u_r$; in [[Riemann-Problem-Shock-Solution]], it is evaluated only for $t > 0$ and under the hypothesis $u_r < u_l$, so neither denominator vanishes where the theorem uses it.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.riemannShock`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.riemannShock (F : ℝ → ℝ) (u_l u_r x t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
