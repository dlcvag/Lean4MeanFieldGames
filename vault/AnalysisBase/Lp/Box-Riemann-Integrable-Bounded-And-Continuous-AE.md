---
type: "theorem"
title: "A Riemann-integrable function on a box is bounded and almost everywhere continuous"
summary: "A Riemann-integrable function on a box in R^d is bounded on the closed box, and a real-valued one is continuous within the closed box at almost every point of it."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-criterion", "project-lemma"]
aliases: ["Riemann-integrable implies bounded and almost everywhere continuous"]
lean: ["AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann", "AnalysisBase.Lp.continuousWithinAt_ae_of_boxIntegrable_riemann"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite index set, let $I$ be a box in $\mathbb{R}^\iota$, that is, a product of nondegenerate intervals $(l_i, u_i]$ with $l_i < u_i$ for every $i \in \iota$, and let $\overline{I} = \prod_i [l_i, u_i]$ be the closed box. Suppose that $f$ is Riemann-integrable on $I$ (in the sense of the box integral with Riemann integration parameters and the volume of boxes). Then:
- if $f : \mathbb{R}^\iota \to E$ takes values in a real normed space $E$, the image $f(\overline{I})$ is a bounded subset of $E$;
- if $f : \mathbb{R}^\iota \to \mathbb{R}$ is real-valued, then for $\mathcal{L}^\iota$-almost every $x \in \overline{I}$, $f$ is continuous within $\overline{I}$ at $x$.

## Why it matters

These are the necessity directions of [[Box-Lebesgue-Criterion-Riemann-Integrability]]. They are also what makes the boundedness hypothesis of Friedman's Theorem 2.11.2 in [[Riemann-Integral-Eq-Lebesgue-Integral]] redundant.

## Proof idea

If $f$ were unbounded on $\overline{I}$, one could vary the tag of a single box in a fine tagged partition to change the Riemann sum by an arbitrary amount, contradicting convergence of the Riemann sums. For continuity, the set of points of $\overline{I}$ at which the oscillation of $f$ within $\overline{I}$ exceeds $1/(n+1)$ is covered, up to boundary faces of measure zero, by boxes of a fine partition of arbitrarily small total volume, so it is a null set; the discontinuity set is the countable union of these sets over $n$.

## Fidelity

These are companion results to [[Box-Lebesgue-Criterion-Riemann-Integrability]] with no separate statement in a source we have checked, so no source is listed. The two items have different hypotheses on the codomain: boundedness is proved for functions with values in an arbitrary real normed space and the second item only for real-valued functions, as in the Lean statements, which are two separate theorems covered by this one note. Merging this note into the note of the criterion, whose proof idea uses both, would be the better long-term shape.

Vacuity check: Riemann-integrable functions on boxes exist, for example the constant functions and the continuous functions, and for them both conclusions are non-empty statements. The conclusions are about boundedness of a set and about the measure of the set of points where a predicate fails, so no junk value of an integral or of `fderiv` is involved. No project-specific definition enters the statement.

No source prints this result; it is a project lemma. The book cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → E}
  (hf :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
  Bornology.IsBounded (f '' BoxIntegral.Box.Icc I)
```

**Proof record:** [[Box-Riemann-Integrable-Bounded-And-Continuous-AE.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
