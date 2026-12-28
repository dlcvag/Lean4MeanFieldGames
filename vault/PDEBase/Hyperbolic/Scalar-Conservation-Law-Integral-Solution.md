---
type: "definition"
title: "Integral solution of a scalar conservation law"
summary: "A bounded function on ℝ × (0, ∞) satisfying the weak integral formulation of u_t + F(u)_x = 0 with initial datum g against all compactly supported C¹ test functions on ℝ × [0, ∞)."
tags: ["pde", "hyperbolic", "conservation-laws"]
aliases: []
lean: ["PDEBase.Hyperbolic.IsIntegralSolution"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

For a flux function $F : \mathbb{R} \to \mathbb{R}$ and an initial datum $g : \mathbb{R} \to \mathbb{R}$, a function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is an **integral solution** of the scalar conservation law $u_t + F(u)_x = 0$ with initial condition $u(\cdot, 0) = g$ if $(x, t) \mapsto u(x, t)$ belongs to $L^\infty(\mathbb{R} \times (0, \infty))$ and, for every function $v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ that is $C^1$ on the closed upper half-plane $\mathbb{R} \times [0, \infty)$ and whose support $\{(x, t) \in \mathbb{R} \times [0, \infty) : v(x, t) \ne 0\}$ has compact closure, the functions
$$
(x, t) \mapsto u(x, t)\,v_t(x, t) + F(u(x, t))\,v_x(x, t)
$$
on $\mathbb{R} \times (0, \infty)$ and $x \mapsto g(x)\,v(x, 0)$ on $\mathbb{R}$ are Lebesgue integrable and satisfy
$$
\int_{\mathbb{R} \times (0, \infty)} \bigl(u(x, t)\,v_t(x, t) + F(u(x, t))\,v_x(x, t)\bigr)\,d(x, t) + \int_{\mathbb{R}} g(x)\,v(x, 0)\,dx = 0.
$$

## Why it matters

Classical solutions of nonlinear scalar conservation laws break down in finite time due to crossing characteristics and shock formation. Integral solutions provide the weak formulation needed to state the Rankine–Hugoniot jump condition ([[Rankine-Hugoniot-Piecewise-Constant]]) and solve Riemann's problem ([[Riemann-Problem-Shock-Solution]], [[Riemann-Problem-Rarefaction-Solution]]).

## Fidelity

This formalizes Evans (2010), §3.4.1, Definition and equations (2) and (4), printed p. 136 (repeated as §3.4.3, equation (37)(i), printed p. 149). Differences from Evans:
- Evans tests against $v \in C_c^\infty(\mathbb{R} \times [0, \infty))$, whereas Lean tests against $C^1$ functions on `{p : ℝ × ℝ | 0 ≤ p.2}` whose support in $\mathbb{R} \times [0, \infty)$ has compact closure (equivalent by mollification when $u \in L^\infty$ and $F$ is continuous on the essential range of $u$).
- Lean explicitly requires `IntegrableOn` for the space-time integrand and `Integrable` for the initial-time integrand inside the definition, preventing Mathlib's `∫ = 0` convention for non-integrable functions from making the identity vacuous.

Vacuity check: the definition is satisfiable (e.g., $F \equiv 0$, $g \equiv 0$, $u \equiv 0$). At every point $(x, t)$ in the integration region $\{p : p.2 > 0\}$, the closed upper half-plane $\{p : p.2 \ge 0\}$ is an ambient neighborhood of $(x, t)$, so `ContDiffOn ℝ 1 v {p | 0 ≤ p.2}` guarantees that both `deriv (fun s => v (p.1, s)) p.2` and `deriv (fun y => v (y, p.2)) p.1` are genuine classical partial derivatives everywhere on $\mathbb{R} \times (0, \infty)$. Explicit integrability is required for both integrals, and no division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.IsIntegralSolution`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.IsIntegralSolution (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
