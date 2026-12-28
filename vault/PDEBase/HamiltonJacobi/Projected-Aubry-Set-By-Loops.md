---
type: "definition"
title: "The projected Aubry set by loops"
summary: "Definition 7.44 of Tran: the points y such that the actions of L + c along loops at y of duration more than δ have greatest lower bound 0."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "aubry-set"]
aliases: ["Definition 7.44 of Tran"]
lean: ["PDEBase.HamiltonJacobi.projectedAubrySetByLoops"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $c, \delta \in \mathbb{R}$. The **projected Aubry set by loops** of $L$ at level $c$ and duration $\delta$ is the set of points $y \in \mathbb{R}^n$ such that $0$ is the greatest lower bound of the [[Loop-Action-Values]] of $L$ at level $c$, duration $\delta$, at $y$:
$$
\inf\Bigl\{\int_0^t \bigl(L(\gamma, \gamma') + c\bigr)\, ds : t > \delta,\ \gamma \text{ a loop on } \mathbb{T}^n \text{ at } y \text{ on } [0, t]\Bigr\} = 0 .
$$

## Why it matters

It is the Lagrangian definition of the Aubry set: a point is in it when one can go around long loops through it at almost no cost. For a periodic Tonelli Lagrangian at $c = \overline{H}(0)$ it is the [[Projected-Aubry-Set]] for every $\delta > 0$ ([[Projected-Aubry-Set-Loop-Characterization]]); from it the book derives the differentiability of $S(\cdot, y)$ at $y$ ([[Periodic-Metric-Subsolution-Differentiable-On-Aubry]]) and the two-sided calibrated curves of [[Aubry-Calibrated-Line]].

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.44, `chapter-weakkam.tex`, lines 1952–1959 (display `eq: def y in Aubry`).
2. Differences from the book:
   - The book's infimum equal to $0$ is "$0$ is the greatest lower bound of the set", so that a set unbounded below, whose Lean infimum is $0$, does not count, and an empty set does not count (owner's decision 4 of 13 December 2026).
   - The book fixes some $\delta > 0$; here $\delta$ is a parameter. [[Projected-Aubry-Set-Loop-Characterization]] shows the set does not depend on $\delta > 0$, which is the content of Remark 7.43 and what makes the book's definition meaningful.
   - The level $c$ is a parameter; the book has $\overline{H}(0)$, and the theorems take $c$ to be a [[Cell-Constant]] at $0$ of the Hamiltonian of $L$.
   - The set is given in the lift, as a subset of $\mathbb{R}^n$; it is $\mathbb{Z}^n$-invariant when $L$ is periodic in $x$.
3. Misprints: row 74 of `paper_registry/misprints/Tran2021.md` ($t > \delta$ against $T \ge \delta$); the formal definition uses $t > \delta$, as printed.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.projectedAubrySetByLoops`, in `PDEBase.Spec.HamiltonJacobi.AubrySetLoops`

```lean
PDEBase.HamiltonJacobi.projectedAubrySetByLoops {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c δ : ℝ) :
  Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
