---
type: "definition"
title: "Measure-theoretic exterior"
summary: "Points of Euclidean space where a set has Lebesgue density zero."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.measureTheoreticExterior"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer and let $E \subseteq \mathbb{R}^n$ be an arbitrary subset.
The measure-theoretic exterior of $E$ is the subset of $\mathbb{R}^n$ defined by
$$
O(E) := \left\{ x \in \mathbb{R}^n : \lim_{r \to 0^+} \frac{\mathcal{L}^n(\overline{B}(x, r) \cap E)}{\mathcal{L}^n(\overline{B}(x, r))} = 0 \right\},
$$
where $\overline{B}(x, r)$ denotes the closed Euclidean ball of center $x$ and radius $r$, and $\mathcal{L}^n$ denotes $n$-dimensional Lebesgue outer measure.

## Why it matters

Together with the [[Measure-Theoretic-Interior]], the measure-theoretic exterior partitions $\mathbb{R}^n$ into interior, exterior, and the [[Measure-Theoretic-Boundary]], and is Borel measurable for every subset $E \subseteq \mathbb{R}^n$ ([[Measurable-Measure-Theoretic-Exterior]]).

## Proof idea

This is a definition; its equivalence with the $r^n$-normalized ratio and its Borel measurability are proved in the same module.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.8, Definition 5.13, printed p. 250.

Definition 5.13 normalizes the ratio by $r^n$ instead of $\mathcal{L}^n(\overline{B}(x, r))$; since the two denominators differ by the positive finite constant $\mathcal{L}^n(\overline{B}(0, 1))$, the resulting sets are identical (proved as `mem_measureTheoreticExterior_iff_div_rpow`). Lean uses `MeasureTheory.volume` (Lebesgue outer measure on `EuclideanSpace ℝ (Fin n)`) and `ENNReal` division, requiring no measurability hypothesis on $E$. Along `𝓝[>] 0`, `volume (closedBall x r)` is strictly positive and finite, so the division is never degenerate. Dimension $n = 0$ is also included and well-behaved.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.measureTheoreticExterior`, in `AnalysisBase.Spec.BoundedVariation.MeasureTheoreticBoundary`

```lean
AnalysisBase.BoundedVariation.measureTheoreticExterior {n : ℕ}
  (s : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
