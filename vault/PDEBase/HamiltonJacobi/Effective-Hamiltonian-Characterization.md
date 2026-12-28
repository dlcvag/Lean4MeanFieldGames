---
type: "theorem"
title: "The effective Hamiltonian is the constant of the cell problem"
summary: "For a periodic coercive Hamiltonian, the effective Hamiltonian at p is a constant of the cell problem, and it equals every constant of the cell problem at p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian", "PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_isCellConstant"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CellProblemExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $p \in \mathbb{R}^n$, and let $\overline{H}$ be its [[Effective-Hamiltonian]].

1. $\overline{H}(p)$ is a [[Cell-Constant]] of $H$ at $p$: there is a continuous $\mathbb{Z}^n$-periodic [[Cell-Solution]] of $H(y, p + Dv) = \overline{H}(p)$.
2. If $c$ is a cell constant of $H$ at $p$, then $\overline{H}(p) = c$.

## Why it matters

These two facts say that $\overline{H}(p)$, defined by a choice, is the constant of Definition 4.4, the unique $c$ for which the cell problem is solvable. Every later result uses $\overline{H}$ through them, and part 2 is how $\overline{H}$ is computed in examples: exhibit one continuous periodic solution ([[Effective-Hamiltonian-One-Dimension]]).

## Proof idea

By [[Cell-Problem-Existence]] a cell constant exists, so the choice operator returns one (part 1); by [[Cell-Constant-Uniqueness]] any other equals it (part 2).

## Fidelity

1. Tran (2021), Definition 4.4, `chapter-periodic.tex`, lines 255–259, which defines $\overline{H}(p)$ as the constant of Theorem 4.3.
2. Differences from the book: the book defines $\overline{H}(p)$ directly as that constant, so these statements are what makes the Lean definition by choice the book's; they are not separate items of the book. The solution is continuous and periodic on $\mathbb{R}^n$ rather than Lipschitz on the torus (see [[Cell-Constant]]).
3. Vacuity check: the hypothesis is satisfiable ($H(y, q) = \lVert q \rVert^2$). Part 1 shows that the chosen value is a genuine cell constant, so no junk value of the choice survives. No integral, infimum, supremum or division appears.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence`

**Lean:** `PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

```lean
PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.IsCellConstant H p (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p)
```

**Proof record:** [[Effective-Hamiltonian-Characterization.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
