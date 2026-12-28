---
type: "theorem"
title: "Right-continuous representatives of BV functions"
summary: "A real function of bounded variation on the line has an a.e.-equal right-continuous BV representative whose open-interval variation is given by the Stieltjes variation measure."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_exists_right_continuous_representative"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "BV-RIGHT-CONTINUOUS-REPRESENTATIVE"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $f:\mathbb R\to\mathbb R$ have bounded pointwise variation on $\mathbb R$, and let $\nu_f$ be its signed Stieltjes measure. Then there is $g:\mathbb R\to\mathbb R$ of bounded pointwise variation on $\mathbb R$, equal to $f$ almost everywhere, and right-continuous at every point, such that for all $a,b\in\mathbb R$,
$$
\lvert \nu_f\rvert ((a,b))=\operatorname{Var}(g;(a,b)).
$$

## Why it matters

It is the normalization step towards [[Interval-Distributional-BV-And-Normalized-Representative]]: a raw representative can have strictly larger pointwise variation than its derivative measure.

## Proof idea

Take $g$ to be the right limit of $f$. It is BV and right-continuous, it agrees with $f$ off the countable set of discontinuities, and its Stieltjes measure is that of $f$ by [[BV-Right-Limit-Stieltjes-Measure]]. Mathlib's identity of the open-interval variation of a right-continuous function with its variation measure finishes the proof.

## Fidelity

Auxiliary pointwise-BV statement in the normalization context of Evans–Gariepy (1992), §5.10.1, Theorem 1 and proof, pp. 217–219; not the full distributional equivalence.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.bv_exists_right_continuous_representative`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.bv_exists_right_continuous_representative {f : ℝ → ℝ}
  (hf : BoundedVariationOn f Set.univ) :
  ∃ g,
    BoundedVariationOn g Set.univ ∧
      f =ᵐ[MeasureTheory.volume] g ∧
        (∀ (t : ℝ), ContinuousWithinAt g (Set.Ici t) t) ∧
          ∀ (a b : ℝ), hf.vectorMeasure.variation (Set.Ioo a b) = eVariationOn g (Set.Ioo a b)
```

**Proof record:** [[BV-Right-Continuous-Representative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
