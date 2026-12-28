---
type: "definition"
title: "The angular integral of the influx"
summary: "The integral over the circle of the negative part of the quadratic form of the velocity gradient, the density in the small-radius expansion of the influx."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.influxDensity"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $v:\mathbb{R}^2\to\mathbb{R}^2$ and $x\in\mathbb{R}^2$, put
$$\int_0^{2\pi}\bigl(e(\theta)^{\top}Dv(x)\,e(\theta)\bigr)^{-}\,d\theta,\qquad a^-=\max\{-a,0\},$$
where $Dv(x)$ is the Fréchet derivative of $v$ at $x$ applied to $e(\theta)$ and paired with $e(\theta)$ by the [[AG-Unit-Vector|Euclidean inner product]]. It is $0$ where $v$ is not differentiable at $x$.

## Why it matters

It is the coefficient of $r^2m(x)$ in [[AG-Influx-Asymptotics]]. For a symmetric $A=\operatorname{sym}Dv(x)$ it is the [[AG-Collision-Integral|collision integral]] $I(A)$.

## Fidelity

Equation `eq:Fr_asymptotics` (l. 443–484).

- **Junk value.** Where $v$ is not differentiable, Lean's derivative is $0$ and the integral is $0$. Every statement that uses it assumes $v\in C^1$ on the open set.
- **Symmetrization.** The paper's $e^\top A e$ with $A=\operatorname{sym}Dv$ equals $e^\top Dv\,e$; the Lean has the latter, so no symmetrization appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.influxDensity`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.influxDensity (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
