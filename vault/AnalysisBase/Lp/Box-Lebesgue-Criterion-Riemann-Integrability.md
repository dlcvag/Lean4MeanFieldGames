---
type: "theorem"
title: "Lebesgue's criterion for Riemann integrability on a box"
summary: "A real-valued function on a box in R^d is Riemann-integrable if and only if it is bounded on the closed box and continuous within the closed box at almost every point of it."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-criterion", "project-lemma"]
aliases: ["Box Lebesgue criterion"]
lean: ["AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite index set, let $I$ be a box in $\mathbb{R}^\iota$, that is, a product of nondegenerate intervals $(l_i, u_i]$ with $l_i < u_i$ for every $i \in \iota$, let $\overline{I} = \prod_i [l_i, u_i]$ be the closed box, and let $f : \mathbb{R}^\iota \to \mathbb{R}$. Then $f$ is Riemann-integrable on $I$ (in the sense of the box integral with Riemann integration parameters and the volume of boxes) if and only if both of the following hold:
- $f$ is bounded on $\overline{I}$, that is, $f(\overline{I})$ is a bounded subset of $\mathbb{R}$;
- for $\mathcal{L}^\iota$-almost every $x \in \overline{I}$, $f$ is continuous within $\overline{I}$ at $x$.

## Why it matters

This is the $d$-dimensional form of Lebesgue's criterion. The one-dimensional statements [[Lebesgue-Criterion-Riemann-Integrability]] and the unconditional characterization [[Riemann-Interval-Iff-Bounded-And-Continuous-AE]] are obtained from it.

## Proof idea

Necessity is [[Box-Riemann-Integrable-Bounded-And-Continuous-AE]]. For sufficiency, the function extended by $0$ outside $\overline{I}$ is bounded and continuous almost everywhere on $\mathbb{R}^\iota$, and Mathlib's theorem `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt` gives Riemann integrability.

## Fidelity

This is the $d$-dimensional generalization of Lebesgue's criterion, Friedman, *Foundations of Modern Analysis*, Theorem 2.11.1, which is stated on an interval $[a, b]$ and is the content of [[Lebesgue-Criterion-Riemann-Integrability]]. The statement for boxes is not in that source, so no source is listed. Merging this note and the other box-level notes of the module with the one-dimensional notes would be a possible long-term shape. Here the boundedness is part of the characterization, as the Riemann integrability of an unbounded function is impossible, whereas the one-dimensional note assumes it. Continuity is "within $\overline{I}$" and the measure is Lebesgue measure restricted to $\overline{I}$, so that the statement depends only on the values of $f$ on $\overline{I}$.

Vacuity check: boxes exist in every finite dimension, including the case of an empty index set, where $\mathbb{R}^\iota$ is a point and the box integral is the value of $f$ at it. For the function $f = 0$ both sides of the equivalence hold, and for an unbounded function both sides fail, so the equivalence is not trivially true or false. The predicate `BoxIntegral.Integrable` and the boundedness are Propositions and the almost-everywhere statement refers to a measure, so no junk value of an integral or of a derivative is involved. No project-specific definition enters the statement.

No source prints this result; it is a project lemma. The book cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae.{u_1} {ι : Type u_1}
  [Fintype ι] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ} :
  BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume ↔
    Bornology.IsBounded (f '' BoxIntegral.Box.Icc I) ∧
      ∀ᵐ (x : ι → ℝ) ∂MeasureTheory.volume.restrict (BoxIntegral.Box.Icc I),
        ContinuousWithinAt f (BoxIntegral.Box.Icc I) x
```

**Proof record:** [[Box-Lebesgue-Criterion-Riemann-Integrability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
