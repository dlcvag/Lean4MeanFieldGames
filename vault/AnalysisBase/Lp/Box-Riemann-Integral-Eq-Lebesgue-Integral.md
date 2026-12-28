---
type: "theorem"
title: "Consistency of the Riemann and Lebesgue integrals on a box"
summary: "Every real-valued function that is Riemann-integrable on a box in R^d is Lebesgue-integrable on the closed box, with the same integral."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-integral", "project-lemma"]
aliases: ["Box Riemann and Lebesgue integrals agree"]
lean: ["AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite index set, let $I$ be a box in $\mathbb{R}^\iota$, that is, a product of nondegenerate intervals $(l_i, u_i]$ with $l_i < u_i$ for every $i \in \iota$, let $\overline{I} = \prod_i [l_i, u_i]$ be the closed box, and let $f : \mathbb{R}^\iota \to \mathbb{R}$ be Riemann-integrable on $I$ (in the sense of the box integral with Riemann integration parameters and the volume of boxes). Then $f$ is Lebesgue-integrable on $\overline{I}$, and the Riemann integral of $f$ over $I$ equals its Lebesgue integral:
$$
\int_I f \, d\mathrm{vol} \;=\; \int_{\overline{I}} f(x) \, dx.
$$

## Why it matters

This is the $d$-dimensional form of [[Riemann-Integral-Eq-Lebesgue-Integral]], from which the one-dimensional statement is obtained by identifying $\mathbb{R}$ with $\mathbb{R}^{\{0\}}$.

## Proof idea

By [[Box-Riemann-Integrable-Bounded-And-Continuous-AE]], $f$ is bounded on $\overline{I}$ and continuous within $\overline{I}$ almost everywhere. Extending $f$ by $0$ outside $\overline{I}$ gives a bounded function that is continuous almost everywhere on $\mathbb{R}^\iota$ and is hence Lebesgue-integrable on $\overline{I}$, and Mathlib's comparison of the box integral with the Lebesgue integral for such functions identifies the two integrals.

## Fidelity

This is the $d$-dimensional generalization of Friedman, *Foundations of Modern Analysis*, Theorem 2.11.2, whose one-dimensional form is [[Riemann-Integral-Eq-Lebesgue-Integral]]; the box form is not in that source, so no source is listed. Merging this note with the one-dimensional note would be a possible long-term shape. The Lebesgue integral is over the closed box $\overline{I}$; since the boundary of a box is a null set, this is the same as the integral over the box itself.

Vacuity check: both integrals are well defined here: the first conclusion asserts the Lebesgue integrability of $f$ on $\overline{I}$, which excludes the value $0$ assigned to non-integrable functions, and the box integral is defined by hypothesis, since $f$ is Riemann-integrable. The hypothesis is satisfied, for example, by constants and by continuous functions. No project-specific definition enters the statement.

No source prints this result; it is a project lemma. The book cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable.{u_1} {ι : Type u_1}
  [Fintype ι] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ}
  (hf :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
  MeasureTheory.IntegrableOn f (BoxIntegral.Box.Icc I) MeasureTheory.volume ∧
    BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume =
      ∫ (x : ι → ℝ) in BoxIntegral.Box.Icc I, f x
```

**Proof record:** [[Box-Riemann-Integral-Eq-Lebesgue-Integral.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
