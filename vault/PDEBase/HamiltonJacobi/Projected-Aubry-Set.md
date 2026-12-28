---
type: "definition"
title: "The projected Aubry set"
summary: "Definition 7.32 of Tran: the points y at which x ↦ S(x, y) is a viscosity solution of the cell problem H(x, Du) = c on the whole torus, given as a Z^n-invariant subset of R^n."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Definition 7.32 of Tran", "Aubry set"]
lean: ["PDEBase.HamiltonJacobi.projectedAubrySet"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and let $c \in \mathbb{R}$. The **projected Aubry set** of $H$ at level $c$ is the set of points $y \in \mathbb{R}^n$ such that the function $x \mapsto S(x, y)$, with $S$ the [[Periodic-Metric-Subsolution]], is a [[Cell-Solution]] of $H(x, Du) = c$ on $\mathbb{R}^n$.

## Why it matters

The function $S(\cdot, y)$ is always a solution away from $y$ and its translates ([[Periodic-Metric-Subsolution-Properties]]); the Aubry set collects the vertices where the supersolution test also holds at $y$. It is nonempty and compact ([[Projected-Aubry-Set-Nonempty]], [[Projected-Aubry-Set-Compact]]), it is exactly where no subsolution can be strict ([[Projected-Aubry-Set-Strict-Subsolution-Characterization]], [[Strict-Subsolution-Off-Aubry-Set]]), and it is a uniqueness set for the cell problem ([[Aubry-Set-Comparison]], [[Aubry-Set-Representation-Formula]]). For $H = \lvert p\rvert - V$ it is the zero set of $V$ ([[Projected-Aubry-Set-Norm-Minus-Potential]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.32, `chapter-weakkam.tex`, lines 1510–1516, at the level $\overline{H}(0)$ of `eq: cell 0 maximal sub`.
2. Differences from the book:
   - The level is a parameter $c$; every statement takes $c$ to be a [[Cell-Constant]] at $0$, so $c = \overline{H}(0)$. At other levels the set is not the Aubry set (Lean's value $0$ for $S$ below $\overline{H}(0)$; at $c > \overline{H}(0)$ no point qualifies), and no statement uses them.
   - The book's $\mathcal{A} \subseteq \mathbb{T}^n$ is given by its lift, a subset of $\mathbb{R}^n$. For periodic $H$ it is $\mathbb{Z}^n$-invariant, since $S(x + k, y + k) = S(x, y)$; [[Projected-Aubry-Set-Compact]] states that it is the full preimage of its image in $\mathbb{T}^n$.
   - "Solution" on $\mathbb{T}^n$ is read as a static viscosity solution on $\mathbb{R}^n$ of the periodic function, as [[Cell-Solution]] reads it; continuity of $S(\cdot, y)$ is not part of the definition, and holds by [[Periodic-Metric-Subsolution-Properties]].
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.projectedAubrySet`, in `PDEBase.Spec.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.projectedAubrySet {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
  Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
