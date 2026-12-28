---
type: "definition"
title: "The Lagrangian on the phase space of the torus"
summary: "L read on 𝕋ⁿ × ℝⁿ: its value at (q, v) is L at the lift of q in the half-open unit cell and v."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: []
lean: ["PDEBase.Control.torusLagrangian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. The **Lagrangian on the phase space of the torus** is the function on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) whose value at $(q, v)$ is $L(x, v)$, with $x$ the representative of $q$ in the half-open unit cell.

## Why it matters

It is the integrand of the minimization problems of Mather theory: Theorems 7.9 and 7.18 minimize its integral over flow-invariant and over closed probability measures ([[Mather-Minimization-Flow-Invariant]], [[Mather-Minimization-Closed-Measures]]), and Mather measures are the minimizers ([[Mather-Measure]]). When $L$ is $\mathbb{Z}^n$-periodic in $x$ and continuous, as a [[Periodic-Tonelli-Lagrangian]] is, it is the continuous function on $\mathbb{T}^n \times \mathbb{R}^n$ that the book writes $L(x, v)$.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, Theorem 7.9, lines 337–343, where $L$ is integrated over $\mathbb{T}^n \times \mathbb{R}^n$. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.2.
2. Differences from the book: none in meaning for periodic $L$. For non-periodic $L$ the value depends on the cell chosen, but every statement assumes periodicity.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ its value at $(q, v)$ is $\frac12\lvert v\rvert^2$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.torusLagrangian`, in `PDEBase.Spec.Control.LagrangianFlow`

```lean
PDEBase.Control.torusLagrangian {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (q : PDEBase.Control.TorusPhase n) :
  ℝ
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
