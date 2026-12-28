---
type: "theorem"
title: "The Mather set lies in the energy level $\\overline{H}(0)$"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), every (x, v) in the Mather set has H(x, D_vL(x, v)) = c (Lemma 7.13)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Lemma 7.13 of Tran"]
lean: ["PDEBase.Control.matherSet_subset_energyLevel"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-13-ENERGY-LEVEL"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then every $(x, v)$ in the lift of the [[Mather-Set]] of $L$ satisfies
$$
H(x, D_v L(x, v)) = c,
$$
with $D_v L$ the velocity gradient of [[Lagrangian-Gradients]].

## Why it matters

It places the Mather set in one energy level of the Hamiltonian, the critical one, a first instance of the link between Mather's dynamical objects and the cell problem.

## Proof idea

Take a continuous periodic solution $u$ at level $c$. By [[Mather-Set-Calibrated]] the orbit through $(x, v)$ is calibrated by $u$, so by [[Calibrated-Curve-Differentiability]] $u$ is differentiable at $x$ with $Du(x) = D_v L(x, v)$. A viscosity solution satisfies the equation at points of differentiability, so $H(x, D_v L(x, v)) = H(x, Du(x)) = c$.

## Fidelity

1. Tran (2021), Lemma 7.13, `chapter-weakkam.tex`, lines 455–461; proof lines 464–471.
2. Differences from the book: The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. The set is given by its lift in $\mathbb{R}^n \times \mathbb{R}^n$.
3. Vacuity check: Mather measures exist for every [[Periodic-Tonelli-Lagrangian]] ([[Mather-Minimization-Flow-Invariant]]), so the Mather set and its projection are nonempty and the statement is not vacuous through an empty set; for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the solutions are the constants, and the Mather set is $\mathbb{T}^n \times \{0\}$. There $H(x, p) = \frac12\lvert p\rvert^2$ and $H(x, D_v L(x, 0)) = 0 = c$; the level set $\{H(x, D_v L(x, v)) = 0\}$ is exactly $\mathbb{T}^n \times \{0\}$, so the inclusion is sharp.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.matherSet_subset_energyLevel`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.matherSet_subset_energyLevel {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c) :
  PDEBase.Control.matherSet L ⊆
    {z | PDEBase.Control.hamOfTonelli L z.1 (PDEBase.Control.DvL L z.1 z.2) = c}
```

**Proof record:** [[Mather-Set-Energy-Level.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Lagrangian-Gradients]]
- [[Mather-Set]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
