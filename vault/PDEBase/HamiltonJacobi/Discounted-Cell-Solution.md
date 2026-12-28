---
type: "definition"
title: "Discounted cell solution"
summary: "For a periodic coercive Hamiltonian H, lambda > 0 and p, the discounted cell solution v^lambda(., p) is the bounded continuous viscosity solution of lambda v + H(y, p + Dv) = 0 in R^n; it is 0 when lambda <= 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.discountedCellSolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]], $\lambda \in \mathbb{R}$ and $p \in \mathbb{R}^n$. The **discounted cell solution** $v^\lambda(\cdot, p) : \mathbb{R}^n \to \mathbb{R}$ is defined as follows.

- If $\lambda > 0$, it is a function $v$ that is continuous, has bounded range, and is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda v + H(y, p + Dv) = 0$, that is, of $F(y, r, q) = \lambda r + H(y, p + q)$.
- If $\lambda \le 0$, it is the zero function.

When $\lambda > 0$ the function is chosen by Hilbert's choice operator among the functions with these three properties, and the definition takes, as an argument, the proof that $H$ satisfies the standing assumptions.

## Why it matters

This is the book's $v^\lambda(y, p)$, the solution of the discounted approximation of the cell problem, as a function of $p$. Lemma 4.38 estimates it in $p$ and $\lambda$ ([[Discounted-Cell-Lipschitz-In-P]], [[Discounted-Cell-Rate-Uniform]]), and the rate of convergence results of Section 4.7 use those estimates.

## Behaviour

For $\lambda > 0$, a function with the three properties exists and is unique under the standing assumptions ([[Discounted-Cell-Unique]]), so the choice has exactly one candidate, and $v^\lambda(\cdot, p)$ is that function. [[Discounted-Cell-Solution-Characterization]] states that it is continuous, bounded, $\mathbb{Z}^n$-periodic, a solution, and equal to every bounded continuous solution. Example: for $H(y, q) = \lVert q \rVert^2$ and $p = 0$, $v^\lambda(\cdot, 0) = 0$ for every $\lambda > 0$.

## Fidelity

1. Tran (2021), Section 4.7, `chapter-periodic.tex`, lines 2429–2434: "we write the unique solution to the above as $v^\lambda = v^\lambda(y,p)$", for the equation labelled `eq: discount E-p`.
2. Differences from the book:
   - In Lean the function is `discountedCellSolution hH lam p`, with `hH : IsPeriodicCoerciveHamiltonian H`, and its body is `if 0 < lam then Classical.epsilon (...) else 0`. The argument `hH` is not used by the body (it is written `_hH`); it records that the definition is meant, and used, only for Hamiltonians satisfying the standing assumptions.
   - The book solves the equation on the torus $\mathbb{T}^n$. The Lean chooses among bounded continuous solutions on $\mathbb{R}^n$, with no periodicity asked; there is only one, and it is periodic ([[Discounted-Cell-Solution-Characterization]]), so it is the book's solution read on $\mathbb{R}^n$.
   - The book defines $v^\lambda$ only for $\lambda > 0$. The Lean gives it the value $0$ for $\lambda \le 0$, and every result about it assumes $\lambda > 0$.
   - Before 12 December 2026 the library chose the function from the uniqueness theorem `existsUnique_discounted_solution` itself; the value is the same (see `docs/SPEC_CHANGES.md`).
3. Vacuity check: the only risk is the choice. Without existence the choice would return an unspecified function; the argument `hH` makes every use carry the assumptions under which, for $\lambda > 0$, a solution exists and is unique, so the value is the book's. The junk value for $\lambda \le 0$ is never used by a result. No derivative, integral, infimum, supremum or division appears in the definition, and the differentials in the viscosity solution are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns lines 2429–2434.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.discountedCellSolution`, in `PDEBase.Spec.HamiltonJacobi.DiscountedCell`

```lean
PDEBase.HamiltonJacobi.discountedCellSolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (_hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (lam : ℝ)
  (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ
```

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
