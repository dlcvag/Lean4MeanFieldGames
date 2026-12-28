---
type: "definition"
title: "Pullback of a measure"
summary: "Pullback of a measure along an injective map preserving null-measurability."
tags: ["analysis", "measure-theory"]
aliases: []
lean: ["MeasureTheory.Measure.comap"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma_\alpha)$ and $(\beta, \Sigma_\beta)$ be measurable spaces, let $f : \alpha \to \beta$ be a map, and let $\mu$ be a measure on $\beta$. If $f$ is injective and sends every measurable set $s \in \Sigma_\alpha$ to a $\mu$-null-measurable set $f(s) \subseteq \beta$, the pullback measure *MeasureTheory.Measure.comap* $f\; \mu$ on $\alpha$ is the measure induced by the pullback outer measure, satisfying
$$
(\mathrm{comap}\, f\, \mu)(s) = \mu(f(s))
$$
for every measurable (or $\mathrm{comap}\, f\, \mu$-null-measurable) set $s \subseteq \alpha$. Otherwise, $\mathrm{comap}\, f\, \mu$ is defined to be the zero measure $0$.

## Why it matters

Used in [[Kolmogorov-Riesz]] to restrict Lebesgue measure on $\mathbb{R}^d$ to a bounded open subset $\Omega \subseteq \mathbb{R}^d$ via the subtype inclusion `(↑) : Ω → EuclideanSpace ℝ (Fin d)`.

## Behaviour

- Returns the zero measure $0$ whenever $f$ is not injective or when there exists a measurable set $s \subseteq \alpha$ whose direct image $f(s)$ is not $\mu$-null-measurable.
- For the subtype inclusion `Subtype.val : s → β` of a measurable (or null-measurable) subset $s \subseteq \beta$, `Measure.comap Subtype.val μ` is the standard subspace measure on $s$.

## Fidelity

Standard texts write $\mu|_s$ both for the measure on $\beta$ supported on $s$ (`μ.restrict s`) and for the induced measure on the subtype $s$; Mathlib distinguishes `μ.restrict s : Measure β` from `Measure.comap Subtype.val μ : Measure s`.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.Measure.comap`, in `Mathlib.MeasureTheory.Measure.Comap`

```lean
MeasureTheory.Measure.comap.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
  [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure β) : MeasureTheory.Measure α
```

## Lean dependencies

None with notes.
<!-- generated:end -->
