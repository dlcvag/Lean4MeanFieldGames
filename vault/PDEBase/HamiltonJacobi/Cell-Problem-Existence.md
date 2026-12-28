---
type: "theorem"
title: "Existence and uniqueness for the cell problem"
summary: "For a periodic coercive Hamiltonian and each p there is a Lipschitz periodic solution of the cell problem H(y, p + Dv) = c for some c, and exactly one c admits a continuous periodic solution."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CellProblemExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $p \in \mathbb{R}^n$.

1. There are $c \in \mathbb{R}$, $v : \mathbb{R}^n \to \mathbb{R}$ and $K \ge 0$ such that $v$ is $K$-Lipschitz, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]], $v(0) = 0$, and a [[Cell-Solution]] of $H(y, p + Dv) = c$.
2. There is exactly one $c \in \mathbb{R}$ that is a [[Cell-Constant]] of $H$ at $p$.

## Why it matters

This is the cell problem theorem, the foundation of periodic homogenization: it defines the [[Effective-Hamiltonian]] ([[Effective-Hamiltonian-Characterization]]). Uniqueness is [[Cell-Constant-Uniqueness]].

## Proof idea

The proof is the book's. Take the periodic solutions $v^\lambda$ of [[Discounted-Cell-Problem]], $K$-Lipschitz with $\lvert \lambda v^\lambda \rvert \le C_0$, and set $w^\lambda = v^\lambda - v^\lambda(0)$. Along $\lambda_j = 1/(j + 1)$, the Arzelà–Ascoli theorem on the unit cube, lifted to $\mathbb{R}^n$ by periodicity (`exists_uniform_limit`), gives a subsequence with $w^{\lambda_j} \to v$ uniformly and $-\lambda_j v^{\lambda_j}(0) \to c$. The limit is periodic, $K$-Lipschitz and $v(0) = 0$. Stability under locally uniform convergence, for subsolutions and for supersolutions ([[Static-Viscosity-Supersolution-Stability]]), with errors $\lambda_j \lVert w^{\lambda_j} \rVert_\infty + \lvert \lambda_j v^{\lambda_j}(0) + c \rvert \to 0$, shows that $v$ solves $H(y, p + Dv) = c$. Part 2 is part 1 with [[Cell-Constant-Uniqueness]].

## Fidelity

1. Tran (2021), Theorem 4.3, label `Cell problem theorem`, `chapter-periodic.tex`, statement lines 249–252, proof lines 262–325.
2. Differences from the book:
   - The book's statement is one sentence: there is a unique constant $c$ for which the cell problem has a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$. The Lean gives existence with explicit properties of $v$ (part 1) and the unique existence of the constant (part 2), where the solution need only be continuous and periodic; for coercive $H$ the two readings agree (see [[Cell-Constant]]).
   - The normalization $v(0) = 0$ is added; it is harmless, since constants can be added to solutions.
   - The Lipschitz constant $K$ is existential and depends on $p$.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert^2$, $c = 0$, $v = 0$, $K = 0$). Both conclusions are existence statements with properties checked everywhere; the differentials are sets. No integral, infimum, supremum or division appears.
4. Misprints: row 28 of `paper_registry/misprints/Tran2021.md`: the proof says the limit has $\min v = 0$ (lines 301 and 316), a misprint for $v(0) = 0$, the normalization of $w^\lambda = v^\lambda - v^\lambda(0)$. The Lean uses $v(0) = 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  ∃ c v K,
    LipschitzWith K v ∧
      AnalysisBase.Domains.IsPeriodic v ∧ v 0 = 0 ∧ PDEBase.HamiltonJacobi.IsCellSolution H p c v
```

**Proof record:** [[Cell-Problem-Existence.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Cell-Solution]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
