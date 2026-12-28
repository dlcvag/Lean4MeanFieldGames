---
type: "definition"
title: "Weak gradient"
summary: "A pair of functions that satisfies the integration-by-parts formula against test functions."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.HasWeakGrad"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $u,g_1,g_2$ be locally integrable on $\Omega$. Then $(g_1,g_2)$ is the **weak gradient** of $u$ on $\Omega$ if, for every [[AG-Test-Function|test function]] $\varphi$ on $\Omega$,
$$\int_\Omega u\,\partial_x\varphi=-\int_\Omega g_1\varphi,\qquad \int_\Omega u\,\partial_y\varphi=-\int_\Omega g_2\varphi,$$
with [[AG-Partial-Derivatives|partial derivatives]] $\partial_x,\partial_y$.

The condition itself does not ask that $u,g_1,g_2$ be locally integrable. If one is not, the integrals may be $0$ by the convention for integrals of non-integrable functions, and the condition may hold without any weak derivative: for instance a $u$ integrable on no open set, with $g_1=g_2=0$. It is the weak gradient only for locally integrable $u,g_1,g_2$; [[AG-W11]] asks for integrability.

## Why it matters

It is the gradient $Du$ of a Sobolev function, used in [[AG-W11]], [[AG-W110]] and [[AG-BD-Norm-Identity]], where $D^\perp\psi=(g_2,-g_1)$.

## Fidelity

Standard. The Lean condition does not include integrability: Lean's integral of a function that is not integrable is $0$. Every use asks for integrability of $u,g_1,g_2$ alongside: [[AG-W11]], [[AG-W110]] and [[AG-BD-Norm-Identity]].

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.HasWeakGrad`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.HasWeakGrad (Ω : Set (ℝ × ℝ)) (u g₁ g₂ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
