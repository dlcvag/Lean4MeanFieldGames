---
type: "definition"
title: "The total variation |TD$^2$$\\psi$|($\\Omega$)"
summary: "The supremum of the pairing of $TD^2\\psi$ with test fields of norm at most one, in $[0,\\infty]$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TD2Variation"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi$ be locally integrable on $\Omega$. The **total variation** of $TD^2\psi$ is
$$|TD^2\psi|(\Omega):=\sup\bigl\{\langle TD^2\psi,\Phi\rangle\bigr\}\in[0,\infty],$$
the supremum of the [[AG-TD2-Pairing|pairing]] over [[AG-Test-Function|test functions]] $\Phi_1,\Phi_2$ on $\Omega$ with $\Phi_1^2+\Phi_2^2\le1$ everywhere. Each value is truncated at $0$ before the supremum, which changes nothing since $-\Phi$ is also admissible. When it is finite, $TD^2\psi$ is a finite measure and this is its total variation.

The definition does not ask that $\psi$ be locally integrable. If it is not, the pairings may all be $0$ by the convention for integrals of non-integrable functions, and then the value is $0$ although $\psi$ defines no distribution. It is the total variation of $TD^2\psi$ only for locally integrable $\psi$.

## Why it matters

It is the relaxed energy $\mathcal J[\psi]=\pi^{-1}|TD^2\psi|(\Omega)$ of [[AG-Class-B]], and by [[AG-BD-Norm-Identity]] equals $\sqrt2$ times the BD variation of $D^\perp\psi$.

## Fidelity

The paper takes $|TD^2\psi|(\Omega)$ for $\psi\in W^{1,1}(\Omega)$, as the total variation of a measure. For locally integrable $\psi$ the two agree whenever the supremum is finite, by the Riesz representation theorem (CONVENTIONS, "`|TD²ψ|(Ω)`"); that equality is not stated in Lean. The Lean definition does not include integrability of $\psi$: Lean's integral of a function that is not integrable is $0$, so a function integrable on no open set has variation $0$. Every use asks for integrability alongside: the class [[AG-Class-B]] assumes $\psi\in W^{1,1}(\Omega)$, and so does [[AG-BD-Norm-Identity]].

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TD2Variation`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TD2Variation (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
