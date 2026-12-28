---
type: "definition"
title: "TD$^2$$\\psi$ is an L¹ function"
summary: "A pair of integrable functions that represents the distribution $TD^2\\psi$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.HasTD2Density"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi$ be locally integrable on $\Omega$. A pair $(g_1,g_2)$ is a **density of $TD^2\psi$ on $\Omega$** if $g_1,g_2$ are integrable on $\Omega$ and, for all [[AG-Test-Function|test functions]] $\Phi_1,\Phi_2$ on $\Omega$, the [[AG-TD2-Pairing|pairing]] satisfies $\langle TD^2\psi,\Phi\rangle=\int_\Omega(g_1\Phi_1+g_2\Phi_2)$. The density is unique up to equality almost everywhere. $TD^2\psi\in L^1(\Omega;\mathbb{R}^2)$ means that a density exists.

The condition itself does not ask that $\psi$ be locally integrable. If it is not, the pairings may all be $0$ by the convention for integrals of non-integrable functions, and then $(0,0)$ satisfies the condition although $\psi$ defines no distribution. The condition is a density of $TD^2\psi$ only for locally integrable $\psi$.

## Why it matters

It is the condition $TD^2\psi\in L^1$ in the class [[AG-Class-A]], and it defines its energy.

## Fidelity

The paper writes "$TD^2\psi\in L^1(\Omega;\mathbb{R}^2)$" for $\psi\in W^{1,1}(\Omega)$, meaning that the distribution is represented by an $L^1$ function; that is the Lean condition (CONVENTIONS, "`TD²` as a distribution"). The Lean condition does not include integrability of $\psi$: Lean's integral of a function that is not integrable is $0$, so a function that is integrable on no open set has every pairing $0$ and density $(0,0)$. Every use asks for $\psi\in W^{1,1}(\Omega)$ alongside: the class [[AG-Class-A]], and the hypotheses of [[AG-Disk-Coercivity-Failure]]. Uniqueness a.e. of a density is the fundamental lemma of the calculus of variations and is not stated.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.HasTD2Density`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.HasTD2Density (Ω : Set (ℝ × ℝ)) (ψ g₁ g₂ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
