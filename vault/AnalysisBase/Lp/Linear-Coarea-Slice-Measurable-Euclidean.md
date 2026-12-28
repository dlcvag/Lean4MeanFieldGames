---
type: "theorem"
title: "Measurability of linear coarea slices on $\\mathbb{R}^n \\to \\mathbb{R}^m$"
summary: "For a linear map from n-dimensional to m-dimensional Euclidean space with m at most n, the Hausdorff measure of slices of a Lebesgue-measurable set is almost-everywhere measurable."
tags: ["analysis", "lp-spaces", "measure-theory", "coarea"]
aliases: []
lean: ["AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace"]
challenge: "Challenges.AnalysisBase.Lp.LinearCoarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $m \le n$ be natural numbers, let $L : \mathbb{R}^n \to \mathbb{R}^m$ be a linear map, and let $A \subseteq \mathbb{R}^n$ be Lebesgue-measurable (null-measurable with respect to Lebesgue measure on $\mathbb{R}^n$). Then the function
$$
y \longmapsto \mathcal{H}_{\mathrm{E}}^{n-m}(A \cap L^{-1}\{y\})
$$
from $\mathbb{R}^m$ to $[0, \infty]$, where $\mathcal{H}_{\mathrm{E}}^{d}$ denotes $d$-dimensional Euclidean Hausdorff measure, is almost-everywhere measurable with respect to Lebesgue measure on $\mathbb{R}^m$.

## Why it matters

This is the case of [[Linear-Coarea-Slice-Measurable]] in the coordinates $\mathbb{R}^n \to \mathbb{R}^m$ in which the coarea formula for Lipschitz maps is stated and applied.

## Proof idea

Apply [[Linear-Coarea-Slice-Measurable]] with $E = \mathbb{R}^n$ and $F = \mathbb{R}^m$, whose dimensions are $n$ and $m$.

## Fidelity

This is the specialization of [[Linear-Coarea-Slice-Measurable]] to $E = \mathbb{R}^n$ and $F = \mathbb{R}^m$, and it matches the form of Evans–Gariepy, Lemma 3.4(i), which is stated for $\mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$. The source's statement is already covered by the general note, so merging the two into one note would be the better long-term shape. The spaces are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with their standard volume, and the Hausdorff dimension $n - m$ is a natural-number subtraction, which is the true difference because $m \le n$ is a hypothesis.

Vacuity check: the hypothesis $m \le n$ holds for all $m \le n$, including $m = 0$ and $m = n$, and the null-measurable sets include every Borel set and every Lebesgue-measurable set. The conclusion is a genuine almost-everywhere measurability statement for a $[0,\infty]$-valued function: no integral and no partial function with a default value occurs. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Lemma 3.4(i), p. 126] exact: stated there as here for $L : \mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$; the book's Lebesgue measurability of the slice function is `AEMeasurable` for volume, and $A$ is null-measurable for volume. Anchor: "The coarea formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LinearCoarea`

**Lean:** `AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace`, in `AnalysisBase.Lp.LinearCoarea`

```lean
AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
  {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
  {A : Set (EuclideanSpace ℝ (Fin n))}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  AEMeasurable (fun y => (MeasureTheory.Measure.euclideanHausdorffMeasure (n - m)) (A ∩ ⇑L ⁻¹' {y}))
    MeasureTheory.volume
```

**Proof record:** [[Linear-Coarea-Slice-Measurable-Euclidean.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
