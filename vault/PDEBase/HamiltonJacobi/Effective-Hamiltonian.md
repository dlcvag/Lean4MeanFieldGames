---
type: "definition"
title: "Effective Hamiltonian"
summary: "For a periodic coercive Hamiltonian H, the effective Hamiltonian at p is the constant c for which the cell problem H(y, p + Dv) = c has a continuous periodic viscosity solution."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]]. The **effective Hamiltonian** of $H$ is the function $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ such that, for each $p$, $\overline{H}(p)$ is a [[Cell-Constant]] of $H$ at $p$: the cell problem $H(y, p + Dv) = \overline{H}(p)$ has a continuous $\mathbb{Z}^n$-periodic viscosity solution.

The value $\overline{H}(p)$ is chosen by Hilbert's choice operator among the cell constants of $H$ at $p$, and the definition takes, as an argument, the proof that $H$ satisfies the standing assumptions.

## Why it matters

$\overline{H}$ is the Hamiltonian of the homogenized equation $u_t + \overline{H}(Du) = 0$ ([[Periodic-Homogenization-Cauchy]]). The results of the chapter show that it is well defined ([[Effective-Hamiltonian-Characterization]]), continuous, coercive and Lipschitz when $H$ is ([[Effective-Hamiltonian-Properties]]), has min–max formulas ([[Effective-Hamiltonian-Inf-Sup]], [[Effective-Hamiltonian-Inf-Max]]), is the large-time average of the Cauchy problem ([[Effective-Hamiltonian-Large-Time]]), and is convex for convex $H$ ([[Effective-Hamiltonian-Convex]]).

## Behaviour

Under the standing assumptions a cell constant exists and is unique at every $p$ ([[Cell-Problem-Existence]]), so the choice has exactly one candidate and $\overline{H}(p)$ is that constant; [[Effective-Hamiltonian-Characterization]] states both facts. Since `hH` is an argument, $\overline{H}$ cannot be written for a Hamiltonian that is not known to satisfy the assumptions, and no value of $\overline{H}$ is ever a choice among an empty set. Example: for $n = 1$ and $H(y, p) = \lvert p \rvert - V(y)$ with $V$ continuous, $1$-periodic and $\min V = 0$, $\overline{H}(p) = \max(0, \lvert p \rvert - \int_0^1 V)$ ([[Effective-Hamiltonian-One-Dimension]]).

## Fidelity

1. Tran (2021), Definition 4.4, `chapter-periodic.tex`, lines 255–259.
2. Differences from the book:
   - In Lean the function is `effectiveHamiltonian hH p`, with `hH : IsPeriodicCoerciveHamiltonian H`, and its body is `Classical.epsilon (IsCellConstant H p)`. The argument `hH` is not used by the body (it is written `_hH`); it records that the definition is meant, and used, only for Hamiltonians satisfying the standing assumptions.
   - The book defines $\overline{H}(p)$ as the unique constant of Theorem 4.3. The Lean defines it by a choice among the cell constants, so that the definition can sit in `Spec/` without the theorem; under `hH` the choice is that unique constant ([[Effective-Hamiltonian-Characterization]]). Before 11 December 2026 the library chose from the theorem `existsUnique_isCellConstant` itself; the value is the same (see `docs/SPEC_CHANGES.md`).
   - The book's solution is Lipschitz on the torus; the Lean's cell constant asks for a continuous periodic solution on $\mathbb{R}^n$, which gives the same constant here (see [[Cell-Constant]]).
3. Vacuity check: the only risk is the choice. Without existence the choice would return an unspecified real; the argument `hH` makes every use of $\overline{H}$ carry the assumptions under which a cell constant exists and is unique, so the value is the book's. No derivative, integral, infimum, supremum or division appears in the definition.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Definition 4.4. Row 28 concerns the proof of Theorem 4.3, see [[Cell-Problem-Existence]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (_hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
