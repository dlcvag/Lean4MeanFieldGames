---
type: "definition"
title: "Almost-everywhere strongly measurable function"
summary: "Function equal almost everywhere to the pointwise limit of a sequence of simple functions."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.AEStronglyMeasurable"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma)$ be a measurable space equipped with a measure $\mu$ and let $\beta$ be a topological space. A function $f : \alpha \to \beta$ is almost-everywhere strongly measurable (*MeasureTheory.AEStronglyMeasurable* $f\; \mu$) if there exists a strongly measurable function $g : \alpha \to \beta$ (that is, the pointwise limit on $\alpha$ of a sequence of $\Sigma$-measurable simple functions taking finitely many values) such that $f(x) = g(x)$ for $\mu$-almost every $x \in \alpha$.

## Why it matters

Serves as the standard measurability hypothesis across the $L^p$ and Bochner integration library, appearing in [[Holder-Inequality]], [[Minkowski-Integral-Inequality]], [[Brezis-Lieb]], [[AE-Norm-Convergence-Strong]], [[Vallee-Poussin]], and the Carathéodory measurability results [[AestronglyMeasurable-Nemytskii-Euclidean]], [[AestronglyMeasurable-Gradient-Sections]], and [[AestronglyMeasurable-Sections-Nonnegative-Density]].

## Behaviour

- When $\mu = 0$, every function $f : \alpha \to \beta$ (into a nonempty space $\beta$, or when $\alpha$ is empty) is `AEStronglyMeasurable f 0` because $f = 0$ (or a constant) $\mu$-almost everywhere.
- Requires only `[TopologicalSpace β]` and `[MeasurableSpace α]`, with no measurable-space structure on the codomain $\beta$.
- The Lean declaration has two measurable-space binders on $\alpha$, with no relation assumed between them: `m`, for the simple functions that approximate, and `m₀`, the σ-algebra of $\mu$. Its body is `∃ g, StronglyMeasurable[m] g ∧ f =ᵐ[μ] g`. The Statement describes the usual case, in which both are $\Sigma$, which is what `AEStronglyMeasurable f μ` elaborates to. With another `m`, written `AEStronglyMeasurable[m] f μ`, the predicate can differ: on $\{0,1\}$ with counting measure on the power set, the identity into $\mathbb{R}$ is a simple function, but it isn't `AEStronglyMeasurable[m]` when `m` is the trivial σ-algebra, whose simple functions, and their limits, are constant.

## Fidelity

Matches Bochner's definition of strong $\mu$-measurability (pointwise $\mu$-a.e. limit of simple functions). By Pettis's measurability theorem, when $\beta$ is a separable metrizable space (such as $\mathbb{R}$ or $\mathbb{R}^d$) equipped with its Borel $\sigma$-algebra, `AEStronglyMeasurable f μ` is equivalent to ordinary $\mu$-almost-everywhere Borel measurability (`AEMeasurable f μ`). That equivalence is for the case of the Statement, one σ-algebra for the approximation and for $\mu$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.AEStronglyMeasurable`, in `Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable`

```lean
MeasureTheory.AEStronglyMeasurable.{u_1, u_2} {α : Type u_1} {β : Type u_2} [TopologicalSpace β]
  [m : MeasurableSpace α] {m₀ : MeasurableSpace α} (f : α → β)
  (μ : MeasureTheory.Measure α := by volume_tac) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
