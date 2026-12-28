---
type: "definition"
title: "TD$^2$u = 0 in distributions"
summary: "Two integral identities against test functions."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TD2VanishesOn"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $u$ be locally integrable on $\Omega$. Then $TD^2u=0$ **in distributions on $\Omega$** if, for every [[AG-Test-Function|test function]] $\varphi$ on $\Omega$,
$$\int_\Omega u\,\partial_{xy}\varphi=0,\qquad \int_\Omega u\,(\partial_{xx}\varphi-\partial_{yy}\varphi)=0 .$$
This is the vanishing of the [[AG-TD2-Pairing|pairing]] with $(\Phi_1,0)$ and $(0,\Phi_2)$ for all test fields.

The condition itself does not ask that $u$ be locally integrable. If it is not, both integrals may be $0$ by the convention for integrals of non-integrable functions, and then the condition holds although $u$ defines no distribution. It means $TD^2u=0$ only for locally integrable $u$.

## Why it matters

It defines the zero-trace kernel [[AG-Zero-Trace-Kernel]] and is the hypothesis of [[AG-Kernel-Lemma]].

## Fidelity

Lemma 4.1, `lem:dense_distributional_kernel` (l. 773), for $u\in W^{1,1}(\Omega)$. $TD^2u=(2u_{xy},u_{xx}-u_{yy})$ (l. 700); the Lean states its two components separately, without the factor $2$ in the first, which is the same condition. The Lean condition does not include integrability of $u$: Lean's integral of a function that is not integrable is $0$, so a function integrable on no open set satisfies it. Every use asks for integrability alongside: [[AG-Kernel-Lemma]] assumes $u\in W^{1,1}(\Omega)$, and [[AG-Zero-Trace-Kernel]] asks for $u\in W^{1,1}_0(\Omega)$.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TD2VanishesOn`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TD2VanishesOn (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
