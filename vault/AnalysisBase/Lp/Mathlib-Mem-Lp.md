---
type: "definition"
title: "Membership in Lp for a function"
summary: "Predicate asserting that a function is almost-everywhere strongly measurable and has finite Lp seminorm."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.MemLp"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\varepsilon$ be a topological space equipped with an extended norm $\|\cdot\|_e : \varepsilon \to [0, \infty]$, and let $p \in [0, \infty]$. A function $f : \alpha \to \varepsilon$ belongs to $\mathcal{L}^p(\mu)$ (*MeasureTheory.MemLp* $f\; p\; \mu$) if its [[Mathlib-E-Lp-Norm|$L^p$ seminorm]] is strictly less than $\infty$:
$$
\mathrm{MemLp}(f, p, \mu) \iff \mathrm{eLpNorm}(f, p, \mu) < \infty.
$$
Because $\mathrm{eLpNorm}(f, p, \mu) = \infty$ whenever $f$ is not [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]], $\mathrm{MemLp}(f, p, \mu)$ is equivalent to $f$ being $\mu$-almost-everywhere strongly measurable together with $\int_\alpha^- \|f(x)\|_e^p\, d\mu(x) < \infty$ (for $0 < p < \infty$) or $\operatorname{ess\,sup}_{x} \|f(x)\|_e < \infty$ (for $p = \infty$).

## Why it matters

Used across the $L^p$ chapter for concrete functions prior to quotienting by $\mu$-null sets, including [[Holder-Inequality]], [[Young-Convolution-Inequality]], [[Young-Convolution-Euclidean]], [[Brezis-Lieb]], [[AE-Norm-Convergence-Strong]], [[Weak-Limit-Of-AE-Limit]], [[Weak-Limit-Of-L1-Limit]], [[Finite-Family-Uniform-Lp-Tails]], [[Nemytskii-Lp]], [[MemLp-Of-Mfg-Hamiltonian-Growth]], [[MemLp-Smul-Of-Mfg-Drift-Growth]], and [[Norm-Inner-LpPairing-Le]].

## Behaviour

- At $p = 0$, $\mathrm{eLpNorm}(f, 0, \mu)$ is $0$ if $f$ is `AEStronglyMeasurable f μ` and $\infty$ otherwise, so `MemLp f 0 μ` is equivalent to `AEStronglyMeasurable f μ`.
- At $p = 1$, `MemLp f 1 μ` is equivalent to [[Mathlib-Integrable|`Integrable f μ`]].

## Fidelity

Corresponds to the standard vector space $\mathcal{L}^p(\alpha, \mu; E)$ of individual measurable functions with finite $L^p$ seminorm, before passing to the quotient space [[Mathlib-Lp|$L^p(\alpha, \mu; E)$]].

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.MemLp`, in `Mathlib.MeasureTheory.Function.LpSeminorm.Defs`

```lean
MeasureTheory.MemLp.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε]
  [TopologicalSpace ε] (f : α → ε) (p : ENNReal) (μ : MeasureTheory.Measure α := by volume_tac) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
