---
type: "theorem"
title: "Second differences of solutions on the projected Mather set"
summary: "For a periodic Tonelli Lagrangian there is C such that every continuous periodic solution u of the cell problem satisfies |u(x + h) + u(x − h) − 2u(x)| ≤ C|h|² at every x in the projected Mather set (Theorem 7.15)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.15 of Tran", "thm: Lipschitz graph thm 1"]
lean: ["PDEBase.Control.secondDifference_le_projectedMatherSet"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-15-SECOND-DIFFERENCE"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). There is $C \in \mathbb{R}$ such that for every $c \in \mathbb{R}$ and every continuous $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) [[Cell-Solution]] $u$ of $H(x, Du) = c$ at $0$, every $x$ in the [[Projected-Mather-Set]] of $L$ and every $h \in \mathbb{R}^n$,
$$
\lvert u(x + h) + u(x - h) - 2u(x)\rvert \le C \lvert h\rvert^2 .
$$

## Why it matters

Solutions of the cell problem are only Lipschitz in general; on the projected Mather set they are as regular as $C^{1,1}$ functions in the sense of second differences. This is the first half of Mather's Lipschitz graph theorem ([[Lipschitz-Graph-Theorem]]).

## Proof idea

Take $(x, v)$ in the Mather set and its orbit $x(s)$. Calibration on $[0, 1]$ and $[-1, 0]$ ([[Mather-Set-Calibrated]]) and the subsolution inequality along the shifted curves $x(s) \pm (1 - s)h$ on $[0, 1]$ and $x(s) \pm (1 + s)h$ on $[-1, 0]$ bound the second difference above and below by second differences of $L$ along the orbit, which are $O(\lvert h\rvert^2)$ because $L$ is $C^2$ and the speed on the Mather set is bounded by a constant depending only on $L$ (the energy level, [[Mather-Set-Energy-Level]]).

## Fidelity

1. Tran (2021), Theorem 7.15, label `thm: Lipschitz graph thm 1`, `chapter-weakkam.tex`, lines 516–523; proof lines 526–573.
2. Differences from the book:
   - The book's "$C$ depending only on $H$" is read with $C$ chosen before $c$ and $u$, the faithful and stronger reading (owner's decision 8 of 13 December 2026). The level $c$ is quantified inside; a solution exists only at $c = \overline{H}(0)$, so for other $c$ the statement is empty.
   - The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ ([[Smooth-Periodic-Function]]), and the Mather and Aubry sets are given by their $\mathbb{Z}^n$-invariant lifts (owner's decision 1).
3. Vacuity check: Mather measures exist for every [[Periodic-Tonelli-Lagrangian]] ([[Mather-Minimization-Flow-Invariant]]), so the Mather set and its projection are nonempty and the statement is not vacuous through an empty set; for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the solutions are the constants, and the Mather set is $\mathbb{T}^n \times \{0\}$. For the mechanical example of [[Projected-Mather-Set-Uniqueness]] the projected Mather set is $\mathbb{Z}^n$, a proper subset, and the bound at its points does not follow from the Lipschitz continuity of $u$.
4. Misprints: row 76 of `paper_registry/misprints/Tran2021.md` (the upper bound `eq: Lip graph 4`, line 567, prints $\int_0^1$ and a minus sign before the second $L$; meant are $\int_{-1}^0$ and a plus sign). The statement is not affected.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.secondDifference_le_projectedMatherSet`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.secondDifference_le_projectedMatherSet {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) :
  ∃ C,
    ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous u →
        AnalysisBase.Domains.IsPeriodic u →
          PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u →
            ∀ x ∈ PDEBase.Control.projectedMatherSet L,
              ∀ (h : EuclideanSpace ℝ (Fin n)), |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2
```

**Proof record:** [[Projected-Mather-Set-Second-Difference.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Mather-Set]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
