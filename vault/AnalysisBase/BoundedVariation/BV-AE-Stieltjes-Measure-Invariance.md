---
type: "theorem"
title: "Almost-everywhere equal BV functions have the same Stieltjes measure"
summary: "Real BV functions on the line that agree Lebesgue-almost everywhere determine the same signed Stieltjes measure."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_vectorMeasure_eq_of_ae_eq"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "BV-AE-STIELTJES-MEASURE-INVARIANCE"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $f,g:\mathbb R\to\mathbb R$ have bounded pointwise variation on $\mathbb R$, and suppose $f=g$ almost everywhere for Lebesgue measure. Then the signed Stieltjes measures of $f$ and $g$ are equal.

## Why it matters

It shows the Stieltjes measure is a function of the almost-everywhere class, so it can serve as the distributional derivative in [[Interval-Distributional-BV-And-Normalized-Representative]].

## Proof idea

The set where $f=g$ is dense, so $f$ and $g$ have the same one-sided limits at every point. The Stieltjes measure of each interval depends only on those limits.

## Fidelity

Auxiliary almost-everywhere invariance in the context of Evans–Gariepy (1992), §5.10.1, Theorem 1, p. 217. Not a numbered result of the book.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.bv_vectorMeasure_eq_of_ae_eq`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.bv_vectorMeasure_eq_of_ae_eq {f g : ℝ → ℝ}
  (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ)
  (hfg : f =ᵐ[MeasureTheory.volume] g) : hf.vectorMeasure = hg.vectorMeasure
```

**Proof record:** [[BV-AE-Stieltjes-Measure-Invariance.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
