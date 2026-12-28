---
type: "theorem"
title: "The projected Mather set is a uniqueness set for the cell problem"
summary: "For a periodic Tonelli Lagrangian, two continuous periodic solutions of the cell problem at c = H̄(0) that agree on the projected Mather set are equal (Theorem 7.14)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.14 of Tran", "uniqueness set"]
lean: ["PDEBase.Control.eq_of_eqOn_projectedMatherSet"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-14-UNIQUENESS-SET"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). Let $c \in \mathbb{R}$ and let $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) [[Cell-Solution]]s of $H(x, Du) = c$ at $0$. If $u_1 = u_2$ on the [[Projected-Mather-Set]] of $L$, then $u_1 = u_2$.

## Why it matters

The cell problem can have many solutions; this says that their values on the projected Mather set determine them, a first step towards the selection results for the vanishing discount and vanishing viscosity limits.

## Proof idea

Fix $x$ and a backward characteristic $\xi$ of $u_1$ from $x$. Calibration for $u_1$ and the subsolution inequality for $u_2$ give $u_2(x) - u_1(x) \le (u_2 - u_1)(\xi(t))$ for $t \le 0$. Averaging over $[t, 0]$ and passing to the limit along the construction of Theorem 7.9 gives $u_2(x) - u_1(x) \le \int (u_2 - u_1) \, d\mu$ for a Mather measure $\mu$ ([[Mather-Minimization-Flow-Invariant]]), which is $0$ since $u_1 = u_2$ on the projected support. By symmetry $u_1(x) = u_2(x)$.

## Fidelity

1. Tran (2021), Theorem 7.14, label `thm: Mather set as uniqueness set`, `chapter-weakkam.tex`, lines 475–480; proof lines 483–509.
2. Differences from the book: The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ ([[Smooth-Periodic-Function]]), and the Mather and Aubry sets are given by their $\mathbb{Z}^n$-invariant lifts (owner's decision 1).
3. Vacuity check: Mather measures exist for every [[Periodic-Tonelli-Lagrangian]] ([[Mather-Minimization-Flow-Invariant]]), so the Mather set and its projection are nonempty and the statement is not vacuous through an empty set; for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the solutions are the constants, and the Mather set is $\mathbb{T}^n \times \{0\}$. For $L(x, v) = \frac12\lvert v\rvert^2 + V(x)$ with $V \ge 0$ periodic vanishing exactly on $\mathbb{Z}^n$, the projected Mather set is $\mathbb{Z}^n$, and the statement says that a solution is determined by one value, which is not trivial.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.eq_of_eqOn_projectedMatherSet`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.eq_of_eqOn_projectedMatherSet {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₁_cont : Continuous u₁) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₁ : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u₁)
  (hu₂_cont : Continuous u₂) (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
  (hu₂ : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u₂)
  (heq : Set.EqOn u₁ u₂ (PDEBase.Control.projectedMatherSet L)) : u₁ = u₂
```

**Proof record:** [[Projected-Mather-Set-Uniqueness.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Mather-Set]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
