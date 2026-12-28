---
type: "definition"
title: "One-dimensional potential Hamiltonians"
summary: "The Hamiltonians H(y, p) = |p|^2 - V(y) and H(y, p) = |p| - V(y) on the line, written on the one-dimensional Euclidean space."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian", "PDEBase.HamiltonJacobi.normPotentialHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $V : \mathbb{R} \to \mathbb{R}$. On $\mathbb{R}^1$, the one-dimensional Euclidean space, whose points $y$ and $p$ have the single coordinates $y_0$ and $p_0$, two Hamiltonians are defined.

1. The **quadratic potential Hamiltonian** $H(y, p) = \lVert p \rVert^2 - V(y_0)$, that is, $p_0^2 - V(y_0)$.
2. The **norm potential Hamiltonian** $H(y, p) = \lVert p \rVert - V(y_0)$, that is, $\lvert p_0 \rvert - V(y_0)$.

## Why it matters

These are the two Hamiltonians whose effective Hamiltonian is computed in closed form in [[Effective-Hamiltonian-One-Dimension]] (Example 4.17 and Proposition 4.44), the standard examples of an [[Effective-Hamiltonian]] with a flat part.

## Behaviour

Nothing is assumed of $V$: continuity, $1$-periodicity and $\min V = 0$ are hypotheses of the theorems. With $V$ continuous and $1$-periodic both are periodic coercive Hamiltonians (`isPeriodicCoerciveHamiltonian_quadratic`, `isPeriodicCoerciveHamiltonian_norm`). Example: for $V(y) = 1 - \cos(2\pi y)$ the first is $p_0^2 - 1 + \cos(2\pi y_0)$.

## Fidelity

1. Tran (2021), Example 4.17, `chapter-periodic.tex`, lines 1058–1074 (for $|p|^2 - V(y)$), and Proposition 4.44, lines 2875–2891 (for $|p| - V(y)$).
2. Differences from the book: the book writes $H(y, p)$ for $(y, p) \in \mathbb{T} \times \mathbb{R}$ with $V \in C(\mathbb{T})$. The Lean takes $y, p \in \mathbb{R}^1$, so that the general results of the chapter, stated on $\mathbb{R}^n$, apply with $n = 1$, and a function $V$ on $\mathbb{R}$, read through the coordinate $y_0$. On $\mathbb{R}^1$, $\lVert p \rVert = \lvert p_0 \rvert$.
3. Vacuity check: nothing can be vacuous in a definition by formula. No derivative, integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these two Hamiltonians.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian (V : ℝ → ℝ) :
  EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
