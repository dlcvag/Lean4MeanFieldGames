---
type: "definition"
title: "The total variation |Ew|($\\Omega$) of the symmetric gradient"
summary: "The supremum of the pairing with symmetric fields of Frobenius norm at most one."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.symGradVariation"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $w=(w_1,w_2)$ be locally integrable on $\Omega$. The **total variation** of its symmetric gradient is
$$|Ew|(\Omega):=\sup\langle Ew,\Sigma\rangle\in[0,\infty],$$
the supremum of the [[AG-BD-Pairing|pairing]] over [[AG-Test-Function|test functions]] $\sigma_{11},\sigma_{12},\sigma_{22}$ on $\Omega$ with $\sigma_{11}^2+2\sigma_{12}^2+\sigma_{22}^2\le1$ (the Frobenius norm of $\Sigma$ at most one), each value truncated at $0$. When it is finite, $Ew$ is a finite measure and this is its total variation.

The definition does not ask that $w$ be locally integrable. If it is not, the pairings may all be $0$ by the convention for integrals of non-integrable functions, and then the value is $0$ although $w$ defines no distribution. It is the total variation of $Ew$ only for locally integrable $w$.

## Why it matters

It is the seminorm of $BD(\Omega)$. [[AG-BD-Norm-Identity]] computes it for $w=D^\perp\psi$.

## Fidelity

Line 415, for $w\in L^1(\Omega;\mathbb{R}^2)$, with the CONVENTIONS reading ("`BD(Ω)`"): the variation is the supremum, in $[0,\infty]$, and for locally integrable $w$ the paper's measure $Ew$ agrees with it where it is finite, by the Riesz representation theorem, not stated. The Lean definition does not include integrability of $w$: Lean's integral of a function that is not integrable is $0$, so a $w$ integrable on no open set has variation $0$. Its uses ask for integrability: [[AG-BD-Norm-Identity]] has $w=D^\perp\psi$ with an integrable weak gradient.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.symGradVariation`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.symGradVariation (Ω : Set (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ → ℝ) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
