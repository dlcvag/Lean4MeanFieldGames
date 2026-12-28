---
type: "definition"
title: "Measure-theoretic boundary"
summary: "Points of Euclidean space belonging to neither the measure-theoretic interior nor the measure-theoretic exterior of a set."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.measureTheoreticBoundary"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer and let $E \subseteq \mathbb{R}^n$ be an arbitrary subset.
The measure-theoretic boundary of $E$ is the complement in $\mathbb{R}^n$ of the union of the [[Measure-Theoretic-Interior]] $I(E)$ and the [[Measure-Theoretic-Exterior]] $O(E)$:
$$
\partial_* E := \mathbb{R}^n \setminus (I(E) \cup O(E)).
$$

## Why it matters

For a set of finite perimeter, the measure-theoretic boundary agrees up to $\mathcal{H}^{n-1}$-null sets with the reduced boundary and carries the perimeter measure in Federer's theorem.

## Proof idea

This is a definition built directly as the set complement of the union of the measure-theoretic interior and exterior.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.8, Remark following Definition 5.13, printed p. 250; cf. §5.7, Definition 5.7, printed p. 235.

Definition 5.7 characterizes $x \in \partial_* E$ by requiring both $\limsup_{r \to 0^+} \mathcal{L}^n(\overline{B}(x, r) \cap E)/r^n > 0$ and $\limsup_{r \to 0^+} \mathcal{L}^n(\overline{B}(x, r) \setminus E)/r^n > 0$. Because the ratios are nonnegative and $r^n$ differs from $\mathcal{L}^n(\overline{B}(x, r))$ by a positive finite constant, having positive $\limsup$ is equivalent to failing to tend to $0$, so $\mathbb{R}^n \setminus (I(E) \cup O(E))$ coincides identically with Definition 5.7. No measurability hypothesis on $E$ is required, and no degenerate operations occur.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.measureTheoreticBoundary`, in `AnalysisBase.Spec.BoundedVariation.MeasureTheoreticBoundary`

```lean
AnalysisBase.BoundedVariation.measureTheoreticBoundary {n : ℕ}
  (s : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
