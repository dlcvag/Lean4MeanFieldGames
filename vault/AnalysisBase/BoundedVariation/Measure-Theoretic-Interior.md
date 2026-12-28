---
type: "definition"
title: "Measure-theoretic interior"
summary: "Points of Euclidean space where the complement of a set has Lebesgue density zero."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.measureTheoreticInterior"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer and let $E \subseteq \mathbb{R}^n$ be an arbitrary subset.
The measure-theoretic interior of $E$ is the subset of $\mathbb{R}^n$ defined by
$$
I(E) := \left\{ x \in \mathbb{R}^n : \lim_{r \to 0^+} \frac{\mathcal{L}^n(\overline{B}(x, r) \setminus E)}{\mathcal{L}^n(\overline{B}(x, r))} = 0 \right\},
$$
where $\overline{B}(x, r)$ denotes the closed Euclidean ball of center $x$ and radius $r$, and $\mathcal{L}^n$ denotes $n$-dimensional Lebesgue outer measure.

## Why it matters

The measure-theoretic interior gives a canonical Borel representative of any Lebesgue-measurable set up to a null set and, together with the [[Measure-Theoretic-Exterior]], defines the [[Measure-Theoretic-Boundary]] used in the structure theory of sets of finite perimeter.

## Proof idea

This is a definition; its basic properties—equivalence with dividing by $r^n$, equivalence with density one for Lebesgue-measurable sets, Borel measurability, and agreement with $E$ up to a null set—are proved in the same module.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.8, Definition 5.13, printed p. 250.

In Definition 5.13, the ratio is written with denominator $r^n$ rather than $\mathcal{L}^n(\overline{B}(x, r))$. Because $\mathcal{L}^n(\overline{B}(x, r)) = r^n \mathcal{L}^n(\overline{B}(0, 1))$ with $0 < \mathcal{L}^n(\overline{B}(0, 1)) < \infty$ in every dimension $n \ge 0$, both denominators define the exact same set (proved as `mem_measureTheoreticInterior_iff_div_rpow`). Lean uses `MeasureTheory.volume` (Lebesgue outer measure on `EuclideanSpace ℝ (Fin n)`) and `ENNReal` division, so no measurability assumption on $E$ is needed. For $r > 0$, `volume (closedBall x r)` is strictly positive and finite, so the `ENNReal` ratio is never a degenerate $0/0$ or $\infty/\infty$ quotient along `𝓝[>] 0`. For $n = 0$, every closed ball of positive radius is the whole singleton space with volume $1$, so the definition remains non-vacuous.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.measureTheoreticInterior`, in `AnalysisBase.Spec.BoundedVariation.MeasureTheoreticBoundary`

```lean
AnalysisBase.BoundedVariation.measureTheoreticInterior {n : ℕ}
  (s : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
