---
type: "definition"
title: "Entropy condition for scalar conservation laws"
summary: "Oleinik's one-sided jump inequality u(x + z, t) - u(x, t) ≤ (C / t) z for some C ≥ 0 and all x ∈ ℝ, t > 0, z > 0."
tags: ["pde", "hyperbolic", "conservation-laws", "entropy"]
aliases: []
lean: ["PDEBase.Hyperbolic.SatisfiesEntropyCondition"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

A function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies the **entropy condition** if there exists a constant $C \ge 0$ such that
$$
u(x + z, t) - u(x, t) \le \frac{C}{t}\,z
$$
for all $x \in \mathbb{R}$, all $t > 0$, and all $z > 0$.

## Why it matters

Integral solutions of scalar conservation laws are not unique in general (for instance, non-physical rarefaction shocks can satisfy the Rankine–Hugoniot condition). Oleinik's one-sided entropy condition selects the physically admissible solution and is verified for both shocks and rarefaction waves in [[Riemann-Problem-Shock-Solution]] and [[Riemann-Problem-Rarefaction-Solution]].

## Fidelity

This formalizes Evans (2010), §3.4.3, Definition and equation (36), printed p. 148 (see also equation (37)(ii), printed p. 149). Requiring $C \ge 0$ explicitly is equivalent to allowing arbitrary $C \in \mathbb{R}$ (since $\max(C, 0)$ also works for $t, z > 0$) and immediately implies Evans's equation (37)(ii) with $C(1 + 1/t)z$.

Vacuity check: the predicate is satisfiable (e.g., $u \equiv 0$ with $C = 0$). Division by $t$ occurs only under the hypothesis $t > 0$, so no division by zero occurs. No derivatives or integrals appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.SatisfiesEntropyCondition`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.SatisfiesEntropyCondition (u : ℝ → ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
