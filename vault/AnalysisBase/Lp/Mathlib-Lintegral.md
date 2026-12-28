---
type: "definition"
title: "Lower Lebesgue integral"
summary: "Extended nonnegative real Lebesgue integral defined as the supremum over simple functions."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.lintegral"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space. For any function $f : \alpha \to [0, \infty]$, its lower Lebesgue integral (*MeasureTheory.lintegral* $\mu\; f$, written $\int_\alpha^- f(x)\, d\mu(x)$) is the supremum in $[0, \infty]$ over all measurable simple functions $g : \alpha \to [0, \infty]$ that are pointwise bounded above by $f$:
$$
\int_\alpha^- f(x)\, d\mu(x) = \sup\left\{ \sum_{v \in g(\alpha)} v \cdot \mu\bigl(g^{-1}(\{v\})\bigr) \;\middle|\; g : \alpha \to_s [0, \infty],\ \forall x \in \alpha,\, g(x) \le f(x) \right\}.
$$
Integration over a subset $s \subseteq \alpha$, written $\int_{x \in s}^- f(x)\, d\mu(x)$, is the lower Lebesgue integral with respect to the restricted measure $\mu|_s$.

## Why it matters

Used directly in [[Minkowski-Integral-Inequality]], [[Vallee-Poussin]], and [[Vallee-Poussin-Converse]], and underlies [[Mathlib-E-Lp-Norm|`eLpNorm`]] and [[Mathlib-Integrable|`Integrable`]].

## Behaviour

- Defined for every function $f : \alpha \to [0, \infty]$ without requiring $f$ to be measurable; when $f$ is not measurable, $\int_\alpha^- f\, d\mu$ is the inner (lower) integral $\sup\{\int_\alpha^- g\, d\mu \mid g \text{ measurable},\, g \le f\}$.
- Obeys the convention $0 \cdot \infty = 0$ in $[0, \infty]$, so values of $f$ equal to $\infty$ on a $\mu$-null set contribute $0$.

## Fidelity

On measurable functions $f : \alpha \to [0, \infty]$, `lintegral μ f` coincides with the standard $[0, \infty]$-valued Tonelli–Lebesgue integral $\int_\alpha f\, d\mu$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.lintegral`, in `Mathlib.MeasureTheory.Integral.Lebesgue.Basic`

```lean
MeasureTheory.lintegral.{u_4} {α : Type u_4} {m : MeasurableSpace α} (μ : MeasureTheory.Measure α)
  (f : α → ENNReal) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
