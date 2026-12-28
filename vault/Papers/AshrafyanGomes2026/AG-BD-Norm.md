---
type: "definition"
title: "The norm of BD($\\Omega$)"
summary: "The $L^1$ norm plus the total variation of the symmetric gradient."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.bdNorm"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $w=(w_1,w_2)$ be integrable on $\Omega$. The **BD norm** of $w$ is
$$\|w\|_{BD(\Omega)}:=\int_\Omega|w|+|Ew|(\Omega)\in[0,\infty],$$
with $|w|=\sqrt{w_1^2+w_2^2}$ and [[AG-BD-Variation]]. $w\in BD(\Omega)$ when it is finite.

The definition is total, and outside integrable $w$ it is not a norm of $w$. When the scalar function $|w|$ is not integrable on $\Omega$, the first term is $0$ by the convention for integrals of non-integrable functions, not $\infty$. (This is a condition on $|w|$, not on $w$: a field that isn't measurable can have an integrable norm, and then the first term is $\int_\Omega|w|$.) The second term is then whatever [[AG-BD-Variation]] gives, which may be $0$ or not: the value is not determined by $|w|$ alone.

## Why it matters

It is the norm whose compactness underlies Sections 4–5 of the paper; here only its value for $D^\perp\psi$ is computed ([[AG-BD-Norm-Identity]]).

## Fidelity

Line 416, for $w\in L^1(\Omega;\mathbb{R}^2)$. The $L^1$ part is the integral of the Euclidean norm, as a real number turned into $[0,\infty]$ by `ENNReal.ofReal`. Lean's integral of a function that is not integrable is $0$, so when $|w|$ is not integrable on $\Omega$ the Lean value is the variation term alone. That term need not vanish: some pairings can be nonzero even then (the Codex audit of 10 December 2026 gives an example on $(0,1)^2$). Its only use, [[AG-BD-Norm-Identity]], has $w=D^\perp\psi$ with an integrable weak gradient.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them. Revised 10 December 2026 after the next Codex audit, which showed that the value outside integrable $w$ need not be $0$: the Statement and this paragraph no longer say that it is.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.bdNorm`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.bdNorm (Ω : Set (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ → ℝ) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
