---
type: "definition"
title: "Uniformly integrable family of functions"
summary: "Family of functions with uniformly absolutely continuous Lp seminorms and a uniform Lp bound."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.UniformIntegrable"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\beta$ be a normed additive commutative group, let $p \in [0, \infty]$, and let $(f_i)_{i \in \iota}$ be an indexed family of functions $f_i : \alpha \to \beta$. The family $(f_i)_{i \in \iota}$ is uniformly integrable (*MeasureTheory.UniformIntegrable* $f\; p\; \mu$) if it satisfies [[Mathlib-Unif-Integrable|uniform absolute continuity]] ($\mathrm{UnifIntegrable}\, f\, p\, \mu$) and there exists a finite constant $C \in [0, \infty)$ such that for every $i \in \iota$, the [[Mathlib-E-Lp-Norm|$L^p$ seminorm]] satisfies
$$
\mathrm{eLpNorm}(f_i, p, \mu) \le C.
$$
Because $\mathrm{eLpNorm}(f_i, p, \mu) = \infty$ whenever $f_i$ is not [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]], this bound automatically entails that every $f_i$ is $\mu$-almost-everywhere strongly measurable and belongs to $\mathcal{L}^p(\mu)$.

## Why it matters

Used in [[Vallee-Poussin]], [[Vallee-Poussin-Converse]], and [[Dunford-Pettis]] to characterize de la Vallée Poussin superlinear integrability and weak sequential compactness in $L^1(\mu)$.

## Behaviour

- On a finite measure space for $1 \le p < \infty$, `UniformIntegrable f p μ` is equivalent to $\sup_{i \in \iota} \int_{\{\|f_i\|^p \ge K\}} \|f_i(x)\|^p\, d\mu(x) \to 0$ as $K \to \infty$ (together with almost-everywhere strong measurability of each $f_i$; this is Mathlib's `uniformIntegrable_iff`, with the tail written as the $L^p$ seminorm of $f_i$ on $\{\|f_i\| \ge K\}$). The definition gives only almost-everywhere strong measurability: on a measure space that isn't complete, a function equal to $0$ almost everywhere but not measurable satisfies `UniformIntegrable` with $C = 0$.
- When $\iota$ is empty, `UniformIntegrable f p μ` holds vacuously with $C = 0$.

## Fidelity

Matches the standard probabilistic and functional-analytic definition of uniform $L^p$-integrability on finite measure spaces: uniform $L^p$ boundedness plus equi-smallness of $L^p$ norms on sets of small measure.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.UniformIntegrable`, in `Mathlib.MeasureTheory.Function.UniformIntegrable`

```lean
MeasureTheory.UniformIntegrable.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3}
  [NormedAddCommGroup β] {x✝ : MeasurableSpace α} (f : ι → α → β) (p : ENNReal)
  (μ : MeasureTheory.Measure α) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
