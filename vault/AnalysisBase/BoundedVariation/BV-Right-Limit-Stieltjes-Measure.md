---
type: "theorem"
title: "Right limits preserve the Stieltjes measure"
summary: "Replacing a BV function on the line by its right limits does not change its signed Stieltjes measure."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_rightLim_vectorMeasure"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "BV-RIGHT-LIMIT-STIELTJES-MEASURE"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $f:\mathbb R\to\mathbb R$ have bounded pointwise variation on $\mathbb R$, and let $f^+(t)=\lim_{s\downarrow t}f(s)$ be its right-limit function, which also has bounded pointwise variation. Then the signed Stieltjes measures of $f^+$ and $f$ are equal.

## Why it matters

It is used in [[BV-Right-Continuous-Representative]] to replace a BV function by its right-continuous normalization without changing its derivative.

## Proof idea

Two finite signed measures on $\mathbb R$ agree if they agree on closed intervals. The Stieltjes measure of $[a,b]$ is a difference of a right limit at $b$ and a left limit at $a$, and taking right limits does not change one-sided limits.

## Fidelity

Auxiliary normalization consequence in the context of Evans–Gariepy (1992), §5.10.1, pp. 217–219. Not a numbered result of the book.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.bv_rightLim_vectorMeasure`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.bv_rightLim_vectorMeasure {f : ℝ → ℝ}
  (hf : BoundedVariationOn f Set.univ) : ⋯.vectorMeasure = hf.vectorMeasure
```

**Proof record:** [[BV-Right-Limit-Stieltjes-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
