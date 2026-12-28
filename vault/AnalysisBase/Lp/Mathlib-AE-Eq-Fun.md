---
type: "definition"
title: "Almost-everywhere equivalence classes of functions"
summary: "Quotient of almost-everywhere strongly measurable functions modulo almost-everywhere equality."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.AEEqFun"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $\beta$ be a topological space. The space $\alpha \to_{\mu} \beta$ (*MeasureTheory.AEEqFun* $\alpha\; \beta\; \mu$, written in Lean as $\alpha \to_{\mathrm{m}}[\mu] \beta$) is the quotient of the subtype of [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] functions $f : \alpha \to \beta$ by the equivalence relation of $\mu$-almost-everywhere equality:
$$
f \sim g \iff \mu\bigl(\{x \in \alpha \mid f(x) \ne g(x)\}\bigr) = 0.
$$

## Why it matters

Serves as the ambient space of equivalence classes inside which [[Mathlib-Lp|$L^p(\alpha, \mu; E)$]] is defined as an additive subgroup, and appears whenever elements of $L^p$ are coerced to equivalence classes or representatives (such as in [[Lp-Duality-Finite-Measure]] and [[Clarkson-First-Inequality]]).

## Behaviour

- When $\mu = 0$ is the zero measure, any two functions are $\mu$-almost-everywhere equal, so `AEEqFun α β 0` is a subsingleton (empty if $\alpha$ is nonempty and $\beta$ is empty, and a single point whenever $\beta$ is nonempty).
- Algebraic operations ($0$, $+$, $-$, scalar multiplication) on $\beta$ lift to `AEEqFun α β μ` whenever the corresponding operations on $\beta$ are continuous.

## Fidelity

Standard textbooks define $L^0(\mu; \beta)$ as the quotient of measurable (or Bochner-measurable) functions modulo $\mu$-null sets; Mathlib uses `AEStronglyMeasurable` so that no Borel $\sigma$-algebra typeclass on $\beta$ is needed to form the quotient.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.AEEqFun`, in `Mathlib.MeasureTheory.Function.AEEqFun`

```lean
MeasureTheory.AEEqFun.{u_1, u_2} (α : Type u_1) (β : Type u_2) [MeasurableSpace α]
  [TopologicalSpace β] (μ : MeasureTheory.Measure α) : Type (max u_1 u_2)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
