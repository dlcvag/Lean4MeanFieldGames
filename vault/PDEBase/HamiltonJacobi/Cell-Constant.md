---
type: "definition"
title: "Constant of the cell problem"
summary: "A real number c is a constant of the cell problem at p if H(y, p + Dv) = c has a continuous periodic viscosity solution v."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsCellConstant"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $p \in \mathbb{R}^n$ and $c \in \mathbb{R}$. The number $c$ is a **constant of the cell problem** of $H$ at $p$ if there is a function $v : \mathbb{R}^n \to \mathbb{R}$ such that

1. $v$ is continuous,
2. $v$ is $\mathbb{Z}^n$-periodic: $v(y + k) = v(y)$ for every $k \in \mathbb{Z}^n$ and every $y$, and
3. $v$ is a [[Cell-Solution]] of $H(y, p + Dv) = c$ on $\mathbb{R}^n$.

## Why it matters

For a [[Periodic-Coercive-Hamiltonian]] there is exactly one such constant at each $p$ ([[Cell-Problem-Existence]], [[Cell-Constant-Uniqueness]]). It is the [[Effective-Hamiltonian]] $\overline{H}(p)$ ([[Effective-Hamiltonian-Characterization]]), and exhibiting one continuous periodic solution is how $\overline{H}(p)$ is computed in the examples ([[Effective-Hamiltonian-One-Dimension]]).

## Behaviour

The predicate is a plain existence statement, defined for every $H$; without the standing assumptions there may be no constant, or several. Example: for $n = 1$, $H(y, q) = \lVert q \rVert^2$ and $p = 0$, the constant $0$ is a cell constant, witnessed by $v = 0$. No $c \neq 0$ is, by [[Cell-Constant-Uniqueness]], since this $H$ is periodic coercive.

## Fidelity

1. Tran (2021), Definition 4.4, `chapter-periodic.tex`, lines 255–259, with Theorem 4.3, lines 249–252.
2. Differences from the book:
   - The book asks for a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$. The Lean asks for a continuous $\mathbb{Z}^n$-periodic solution on $\mathbb{R}^n$. For a periodic coercive $H$ every continuous periodic subsolution is Lipschitz (`IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`, the argument of Lemma 1.32), so the two readings give the same constants for the Hamiltonians of the chapter. For other $H$ the Lean notion may admit more constants.
   - Definition 4.4 names the constant of Theorem 4.3; the Lean predicate only says what it means to be such a constant, and the effective Hamiltonian is defined from it in [[Effective-Hamiltonian]].
3. Vacuity check: satisfiable, as in Behaviour. The solution notion uses sets of Fréchet differentials, so no junk value enters. No integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Definition 4.4.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsCellConstant`, in `PDEBase.Spec.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.IsCellConstant {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
  (c : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
