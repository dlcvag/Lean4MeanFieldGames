---
type: "theorem"
title: "Borel measurability of the measure-theoretic exterior"
summary: "The measure-theoretic exterior of any subset of Euclidean space is a Borel set."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.measurableSet_measureTheoreticExterior"]
challenge: "Challenges.AnalysisBase.BoundedVariation.MeasureTheoreticBoundary"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer and let $E \subseteq \mathbb{R}^n$ be an arbitrary subset.
Then the [[Measure-Theoretic-Exterior]] $O(E)$ is a Borel measurable subset of $\mathbb{R}^n$.

## Why it matters

Borel measurability of $O(E)$ immediately implies Borel measurability of the [[Measure-Theoretic-Interior]] $I(E) = O(E^c)$ and the [[Measure-Theoretic-Boundary]] $\partial_* E = \mathbb{R}^n \setminus (I(E) \cup O(E))$, allowing them to be integrated against and compared with $E$ in the theory of sets of finite perimeter.

## Proof idea

Replace $E$ by a measurable hull $C \supseteq E$ with the same Lebesgue outer measure on every closed ball. By monotonicity of measure and ball-volume scaling, the continuous limit $r \to 0^+$ of the density ratio is zero if and only if the dyadic sequence $r_j = 2^{-j}$ tends to zero. For each fixed radius, $x \mapsto \mathcal{L}^n(\overline{B}(x, r) \cap C) / \mathcal{L}^n(\overline{B}(x, r))$ is Borel measurable by Fubini's theorem, so the set where the sequence converges to $0$ is Borel measurable.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.11, Lemma 5.9(i), printed p. 250.

Lemma 5.9(i) states that $I(E)$, $O(E)$, and $\partial_* E$ are Borel sets for a Lebesgue-measurable set $E$. The Lean theorem `measurableSet_measureTheoreticExterior` proves Borel measurability (`MeasurableSet` with respect to the Borel $\sigma$-algebra on `EuclideanSpace ℝ (Fin n)`) for an arbitrary subset $E \subseteq \mathbb{R}^n$, without assuming measurability of $E$, and includes $n = 0$. The statement is non-vacuous: `MeasurableSet` is the genuine Borel measurability predicate on `EuclideanSpace ℝ (Fin n)`, and no partial functions or default values enter the statement. The challenge `Challenges.AnalysisBase.BoundedVariation.MeasureTheoreticBoundary` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.MeasureTheoreticBoundary`

**Lean:** `AnalysisBase.BoundedVariation.measurableSet_measureTheoreticExterior`, in `AnalysisBase.BoundedVariation.MeasureTheoreticBoundary`

```lean
AnalysisBase.BoundedVariation.measurableSet_measureTheoreticExterior {n : ℕ}
  (s : Set (EuclideanSpace ℝ (Fin n))) :
  MeasurableSet (AnalysisBase.BoundedVariation.measureTheoreticExterior s)
```

**Proof record:** [[Measurable-Measure-Theoretic-Exterior.proof]]

## Lean dependencies

- [[Measure-Theoretic-Exterior]]
<!-- generated:end -->
