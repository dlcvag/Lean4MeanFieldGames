---
type: "definition"
title: "Product measure"
summary: "Binary product of two measures on a Cartesian product of measurable spaces."
tags: ["analysis", "measure-theory"]
aliases: []
lean: ["MeasureTheory.Measure.prod"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma_\alpha, \mu)$ and $(\beta, \Sigma_\beta, \nu)$ be measure spaces. When $\nu$ is $s$-finite (that is, a countable sum of finite measures, which includes all $\sigma$-finite measures), the product measure $\mu \times \nu$ (*MeasureTheory.Measure.prod* $\mu\; \nu$) on $(\alpha \times \beta, \Sigma_\alpha \otimes \Sigma_\beta)$ is defined for measurable sets $E \subseteq \alpha \times \beta$ by
$$
(\mu.\mathrm{prod}\, \nu)(E) = \int_\alpha^- \nu\bigl(\{y \in \beta \mid (x, y) \in E\}\bigr)\, d\mu(x).
$$
When $\nu$ is not $s$-finite, $\mu.\mathrm{prod}\, \nu$ is defined to be the zero measure $0$.

## Why it matters

Used in [[Minkowski-Integral-Inequality]] and in the Carathéodory measurability theorems [[AestronglyMeasurable-Nemytskii-Euclidean]], [[AestronglyMeasurable-Gradient-Sections]], and [[AestronglyMeasurable-Sections-Nonnegative-Density]] to state product-space measurability on $\Omega \times \mathbb{R}^d$ or $\alpha \times \beta$.

## Behaviour

- Returns the zero measure $0$ if the second factor $\nu$ is not `SFinite ν` (even if $\mu$ is finite).
- When both $\mu$ and $\nu$ are $\sigma$-finite (`SigmaFinite`), `μ.prod ν` is the unique measure on $\alpha \times \beta$ satisfying $(\mu.\mathrm{prod}\, \nu)(A \times B) = \mu(A)\,\nu(B)$ for all measurable rectangles $A \times B$.

## Fidelity

Standard textbooks construct $\mu \times \nu$ for $\sigma$-finite measures $\mu$ and $\nu$; Mathlib defines `μ.prod ν` via the Giry monad bind whenever $\nu$ is $s$-finite and returns the junk measure $0$ otherwise.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.Measure.prod`, in `Mathlib.MeasureTheory.Measure.Prod`

```lean
MeasureTheory.Measure.prod.{u_4, u_5} {α : Type u_4} {β : Type u_5} [MeasurableSpace α]
  [MeasurableSpace β] (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) :
  MeasureTheory.Measure (α × β)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
