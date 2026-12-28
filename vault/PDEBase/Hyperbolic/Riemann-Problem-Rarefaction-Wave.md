---
type: "definition"
title: "Rarefaction wave for Riemann's problem"
summary: "Self-similar centered rarefaction wave: u_l, then G(x / t) on the fan F'(u_l) ≤ x / t < F'(u_r), then u_r, cases tested in order; Evans's wave for C² uniformly convex F, u_l < u_r and t > 0."
tags: ["pde", "hyperbolic", "conservation-laws", "riemann-problem"]
aliases: []
lean: ["PDEBase.Hyperbolic.riemannRarefaction"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

For a flux function $F : \mathbb{R} \to \mathbb{R}$ and states $u_l, u_r \in \mathbb{R}$, the **Riemann rarefaction wave** is the function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ given, for $x, t \in \mathbb{R}$, by the following cases, tested in order, the first that applies giving the value:
$$
u(x, t) = \begin{cases}
u_l & \text{if } \dfrac{x}{t} < F'(u_l), \\[6pt]
G\!\left(\dfrac{x}{t}\right) & \text{otherwise, if } \dfrac{x}{t} < F'(u_r), \\[6pt]
u_r & \text{otherwise.}
\end{cases}
$$
Here $G$ is the [[Flux-Derivative-Inverse|inverse flux derivative]] of $F$, which picks some $z$ with $F'(z) = y$ when one exists; $F'(v)$ is taken to be $0$ where $F$ is not differentiable at $v$, and $x / t$ to be $0$ when $t = 0$.

In Evans's setting, $F \in C^2(\mathbb{R})$ with $F'' \ge \theta > 0$, $u_l < u_r$ and $t > 0$, $F'$ is a strictly increasing bijection of $\mathbb{R}$, so $F'(u_l) < F'(u_r)$, the three cases are the disjoint regions $x / t < F'(u_l)$, $F'(u_l) \le x / t < F'(u_r)$ and $x / t \ge F'(u_r)$, and $G = (F')^{-1}$ is the genuine inverse. Outside that setting the formula is still defined, but it is not Evans's wave: the case order decides overlapping conditions (for $F(s) = -s^2/2$, $u_l = 0$, $u_r = 1$, $x = -1/2$, $t = 1$, both $x / t < F'(u_l) = 0$ and $x / t \ge F'(u_r) = -1$ hold, and $u = u_l = 0$), and $G$ may depend on an arbitrary choice (for $F(s) = s^3/3$, $F'(z) = 1$ has the two solutions $z = \pm 1$).

## Why it matters

When the flux $F$ is uniformly convex and $u_l < u_r$, characteristics diverge from the origin and leave a fan filled by this continuous self-similar wave, which [[Riemann-Problem-Rarefaction-Solution]] proves is an entropy integral solution of Riemann's problem.

## Fidelity

This formalizes Evans (2010), §3.4.4, equation (56), printed p. 154, which defines the wave for $x \in \mathbb{R}$ and $t > 0$ only, under the standing assumptions there that $F$ is $C^2$ and uniformly convex and $u_l < u_r$. Evans writes $x / t < F'(u_l)$, $F'(u_l) < x / t < F'(u_r)$, and $x / t > F'(u_r)$, whereas the definition closes the middle region at $x / t = F'(u_l)$ and the third at $x / t = F'(u_r)$. In Evans's setting $G(F'(u_l)) = u_l$ and $G(F'(u_r)) = u_r$, so the two formulas agree at every point of $\mathbb{R} \times (0, \infty)$. The values for $t \le 0$, and for fluxes or states outside Evans's setting, are a total extension that is not part of the source; the definition carries no hypotheses, which are stated in the theorems that use it.

Vacuity check: in [[Riemann-Problem-Rarefaction-Solution]], `riemannRarefaction` is used only for $t > 0$, for $C^2$ uniformly convex $F$ and for $u_l < u_r$, where the division, the derivative and the inverse are all classical and uniquely determined. For example, $F(s) = s^2/2$, $u_l = 0$, $u_r = 1$ give $u(x, t) = \min(1, \max(0, x / t))$ for $t > 0$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.riemannRarefaction`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.riemannRarefaction (F : ℝ → ℝ) (u_l u_r x t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
