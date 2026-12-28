---
type: "definition"
title: "Integrable function"
summary: "Almost-everywhere strongly measurable function with finite Bochner L1 seminorm."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.Integrable"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $E$ be a topological space equipped with a continuous extended norm $\|\cdot\|_e : E \to [0, \infty]$ (such as any normed additive group). A function $f : \alpha \to E$ is integrable with respect to $\mu$ (*MeasureTheory.Integrable* $f\; \mu$) if $f$ is [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] and has a finite lower Lebesgue norm integral:
$$
\int_\alpha^- \|f(x)\|_e\, d\mu(x) < \infty.
$$

## Why it matters

Used in [[L1-Weak-AE-Strong]], [[Dunford-Pettis]], [[Dominated-Subsequence]], [[Weak-Limit-Of-L1-Limit]], and [[Integrable-Mfg-Segment-Majorant]] as the hypothesis that $f \in \mathcal{L}^1(\mu; E)$. When $E$ is a real Banach space, it is what makes the [[Mathlib-Integral|Bochner integral]] of $f$ its true integral rather than the default $0$. On an incomplete target the Bochner integral is $0$ by definition (`integral_of_not_completeSpace`), whether or not $f$ is integrable.

## Behaviour

- Equivalent to [[Mathlib-Mem-Lp|`MemLp f 1 μ`]].
- When `Integrable f μ` does not hold, the Bochner integral `∫ x, f x ∂μ` returns $0 \in E$.

## Fidelity

When $E$ is a real Banach space, matches the standard definition of Bochner integrability ($f \in \mathcal{L}^1(\mu; E)$): strong $\mu$-measurability together with $\int_\alpha \|f(x)\|\, d\mu(x) < \infty$. In the generality of the Statement it is only that pair of conditions: $E$ need not be a vector space or complete, and on an incomplete target, such as the finitely supported real sequences with the $\ell^1$ norm, an integrable function can have no integral in $E$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.Integrable`, in `Mathlib.MeasureTheory.Function.L1Space.Integrable`

```lean
MeasureTheory.Integrable.{u_5, u_7} {ε : Type u_5} [TopologicalSpace ε] [ContinuousENorm ε]
  {α : Type u_7} {x✝ : MeasurableSpace α} (f : α → ε)
  (μ : MeasureTheory.Measure α := by volume_tac) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
