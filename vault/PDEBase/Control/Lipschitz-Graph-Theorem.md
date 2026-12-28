---
type: "theorem"
title: "Mather's Lipschitz graph theorem"
summary: "For a periodic Tonelli Lagrangian there is C such that every continuous periodic solution u of the cell problem is differentiable on the projected Mather set, with |u(y) − u(x) − Du(x)·(y − x)| ≤ C|y − x|² and |Du(x) − Du(y)| ≤ C|x − y| there (Theorem 7.16)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.16 of Tran", "thm: Lipschitz graph thm 2", "Lipschitz graph theorem"]
lean: ["PDEBase.Control.lipschitzGraph_projectedMatherSet"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-16-LIPSCHITZ-GRAPH"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). There is $C \in \mathbb{R}$ such that for every $c \in \mathbb{R}$ and every continuous $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) [[Cell-Solution]] $u$ of $H(x, Du) = c$ at $0$:

1. for every $x$ in the [[Projected-Mather-Set]] of $L$, $u$ is differentiable at $x$ and, for every $y \in \mathbb{R}^n$,
$$
\lvert u(y) - u(x) - Du(x) \cdot (y - x)\rvert \le C \lvert y - x\rvert^2 ;
$$
2. for all $x, y$ in the projected Mather set, $\lvert Du(x) - Du(y)\rvert \le C \lvert x - y\rvert$.

## Why it matters

It says that the Mather set is a Lipschitz graph over its projection: $v = D_p H(x, Du(x))$ there, and $Du$ is Lipschitz on $\mathcal{M}_0$. It is the core of Mather's theory and the source of the strict convexity results for $\overline{H}$ of Chapter 8.

## Proof idea

For (i), with $(x, v)$ in the Mather set, $u$ is differentiable at $x$ with $Du(x) = D_v L(x, v)$ ([[Calibrated-Curve-Differentiability]] with [[Mather-Set-Calibrated]]); the one-sided bounds of [[Projected-Mather-Set-Second-Difference]] combined with a first-order Taylor expansion of $L$ along the orbit and the Euler–Lagrange equation give $\lvert u(x + h) - u(x) - Du(x) \cdot h\rvert \le C\lvert h\rvert^2$ for small $h$; for large $h$ both sides are controlled by the Lipschitz constant and oscillation of $u$. For (ii), apply (i) at $x$ and $y$ to a third point $z = y + \lvert x - y\rvert (Du(x) - Du(y))/\lvert Du(x) - Du(y)\rvert$.

## Fidelity

1. Tran (2021), Theorem 7.16, label `thm: Lipschitz graph thm 2`, `chapter-weakkam.tex`, lines 577–591; proof lines 594–651.
2. Differences from the book:
   - (i) includes the differentiability of $u$ on $\mathcal{M}_0$, which the book's statement uses (it writes $Du(x)$) and its proof takes from Lemma 7.12.
   - On the torus $y - x$ is read with the representative of $y$ near $x$; in the lift the bound is asked for every $y \in \mathbb{R}^n$, which is at least as strong: for $\lvert y - x\rvert < 1/2$ the two agree, and for $\lvert y - x\rvert \ge 1/2$ the left side is at most a constant times $\lvert y - x\rvert^2$ by the Lipschitz bound of $u$, after enlarging $C$.
   - The book's "$C$ depending only on $H$" is read with $C$ chosen before $c$ and $u$, the faithful and stronger reading (owner's decision 8 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: Mather measures exist for every [[Periodic-Tonelli-Lagrangian]] ([[Mather-Minimization-Flow-Invariant]]), so the Mather set and its projection are nonempty and the statement is not vacuous through an empty set; for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the solutions are the constants, and the Mather set is $\mathbb{T}^n \times \{0\}$. For the mechanical example of [[Projected-Mather-Set-Uniqueness]] the projected Mather set is $\mathbb{Z}^n$ and the statement says solutions are differentiable at the lattice points, which fails for general Lipschitz functions.
4. Misprints: row 77 of `paper_registry/misprints/Tran2021.md` (line 597 fixes $h \in \mathbb{T}^n$ where $h \in \mathbb{R}^n$ is meant). The statement is not affected.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.lipschitzGraph_projectedMatherSet`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.lipschitzGraph_projectedMatherSet {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) :
  ∃ C,
    ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous u →
        AnalysisBase.Domains.IsPeriodic u →
          PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u →
            (∀ x ∈ PDEBase.Control.projectedMatherSet L,
                DifferentiableAt ℝ u x ∧
                  ∀ (y : EuclideanSpace ℝ (Fin n)),
                    |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C * ‖y - x‖ ^ 2) ∧
              ∀ x ∈ PDEBase.Control.projectedMatherSet L,
                ∀ y ∈ PDEBase.Control.projectedMatherSet L,
                  ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖
```

**Proof record:** [[Lipschitz-Graph-Theorem.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Mather-Set]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
