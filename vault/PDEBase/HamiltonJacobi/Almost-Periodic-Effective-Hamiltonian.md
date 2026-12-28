---
type: "definition"
title: "The effective Hamiltonian in the almost periodic setting"
summary: "For H satisfying the standing assumptions of Chapter 5, Hbar(p) is the unique constant c for which delta-approximate correctors exist for every delta > 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]] and $p \in \mathbb{R}^n$. The **effective Hamiltonian** $\overline{H}(p)$ is the [[Almost-Periodic-Approximate-Corrector|cell constant at $p$]]: the constant $c$ such that for every $\delta > 0$ the inequalities $c - \delta \le H(y, p + Dw) \le c + \delta$ have a bounded uniformly continuous viscosity solution $w$ in $\mathbb{R}^n$.

## Why it matters

It is the Hamiltonian of the limit equation in almost periodic homogenization (Theorem 5.11 of the book), and the object of Section 5.4: its formulas ([[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]), bounds ([[Almost-Periodic-Effective-Hamiltonian-Bounds]]), continuity ([[Almost-Periodic-Effective-Hamiltonian-Continuous]]) and convexity ([[Almost-Periodic-Effective-Hamiltonian-Convex]]).

## Behaviour

Exactly one cell constant exists at each $p$ ([[Almost-Periodic-Cell-Constant]]), so the definition is unambiguous; the Lean picks it with Hilbert's choice operator, and the theorems of [[Almost-Periodic-Cell-Constant]] say that the value is that constant. For a periodic $H$ it agrees with the periodic [[Effective-Hamiltonian]].

## Fidelity

Tran (2021), Definition 5.8, `chapter-almostperiodic.tex`, lines 277–289. On 13 December 2026 the definition moved to `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell` (`docs/SPEC_CHANGES.md`). Before, it was the witness of the uniqueness theorem; now it is the choice operator applied to the predicate "is a cell constant at $p$", which needs no theorem. Under the standing assumptions the two have the same value, since exactly one cell constant exists. The argument recording the standing assumptions stays, so that the definition is only used where it is meaningful.

Vacuity check: the value is a genuine cell constant by [[Almost-Periodic-Cell-Constant]]; without that theorem the choice operator would return an arbitrary real number, which is why every statement about it carries the standing assumptions.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell`

```lean
PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (_hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (p : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
