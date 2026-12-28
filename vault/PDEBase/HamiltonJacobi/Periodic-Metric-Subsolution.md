---
type: "definition"
title: "The function S(x, y) on the torus"
summary: "S(x, y), the supremum of v(x) - v(y) over the Lipschitz periodic viscosity subsolutions v of H(x, Dv) = c, with Lean's value 0 where that set of numbers is empty or unbounded above."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["S(x, y) of Tran", "critical Mañé potential"]
lean: ["PDEBase.HamiltonJacobi.periodicMetricSubsolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and let $c \in \mathbb{R}$. For $x, y \in \mathbb{R}^n$,
$$
S(x, y) = \sup \{ v(x) - v(y) \,:\, v \in \mathcal{S}_c \},
$$
where $\mathcal{S}_c$ is the set of [[Periodic-Lipschitz-Subsolutions]] of $H(x, Dv) = c$. When the set of numbers $v(x) - v(y)$ is empty or not bounded above, the value is $0$, Lean's convention for the supremum of such a set of reals.

## Why it matters

At $c = \overline{H}(0)$, $x \mapsto S(x, y)$ is the maximal solution of the cell problem on $\mathbb{T}^n \setminus \{y\}$ vanishing at $y$, and $S$ satisfies the triangle inequality ([[Periodic-Metric-Subsolution-Properties]]). The vertices $y$ at which it is a solution on all of $\mathbb{T}^n$ form the [[Projected-Aubry-Set]], and every solution of the cell problem is determined by its values there through $S$ ([[Aubry-Set-Representation-Formula]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 1474–1477, at the level $\overline{H}(0)$ of `eq: cell 0 maximal sub` (lines 1471–1473); the book calls it the critical Mañé potential at line 1796.
2. Differences from the book:
   - The level is a parameter $c$. Every statement that uses $S$ takes $c$ to be a [[Cell-Constant]] at $0$, which forces $c = \overline{H}(0)$. At $c = \overline{H}(0)$ the set is nonempty (a cell solution is a Lipschitz periodic subsolution) and bounded above (by coercivity, all its members share a Lipschitz constant, and periodicity bounds $v(x) - v(y)$), so the junk value is not reached. At $c < \overline{H}(0)$ there is no periodic subsolution and Lean's value is $0$; no statement uses that level.
   - Only periodic subsolutions count, so $S$ differs from Chapter 2's [[Metric-Subsolution-Function]] $m_c(x, y)$, which takes the supremum over all Lipschitz subsolutions on $\mathbb{R}^n$. Here $S(x, y) = \inf_{k \in \mathbb{Z}^n} m_c(x + k, y)$ is expected, which is not part of any statement.
   - Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$.
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.periodicMetricSubsolution`, in `PDEBase.Spec.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.periodicMetricSubsolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
  (x y : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
