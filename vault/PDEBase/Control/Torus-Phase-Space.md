---
type: "definition"
title: "The phase space of the torus"
summary: "The book's 𝕋ⁿ × ℝⁿ: positions on the unit torus and velocities in ℝⁿ, with the measurable lift to ℝⁿ × ℝⁿ through the half-open unit cell and the projection back."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["𝕋ⁿ × ℝⁿ", "tangent bundle of the torus"]
lean: ["PDEBase.Control.TorusPhase", "PDEBase.Control.torusPhaseLift", "PDEBase.Control.torusPhaseProj"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer. The **phase space of the torus** is $\mathbb{T}^n \times \mathbb{R}^n$, with $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ the unit torus of Mathlib and $\mathbb{R}^n$ the Euclidean space. It comes with two maps:

1. the **lift** $(q, v) \mapsto (x, v)$ to $\mathbb{R}^n \times \mathbb{R}^n$, where $x$ is the representative of $q$ in the half-open unit cell $(0, 1]^n$ ([[Smooth-Periodic-Function]], the section of the torus); it is measurable, and for $n \ge 1$ it is not continuous (for $n = 0$ both spaces are points);
2. the **projection** $(x, v) \mapsto ([x], v)$ from $\mathbb{R}^n \times \mathbb{R}^n$, with $[x]$ the class of $x$ in $\mathbb{T}^n$ ([[Torus-Measure]], the quotient map).

## Why it matters

The book's flow-invariant, closed and Mather measures are probability measures on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Flow-Invariant-Measure]], [[Closed-Measure]], [[Mather-Measure]]). The minimizing ones cannot be moved to $\mathbb{R}^n \times \mathbb{R}^n$: for $L(x, v) = \frac12\lvert v - V\rvert^2$ with $V \ne 0$ the Euler–Lagrange flow is $(x, v) \mapsto (x + tv, v)$, and an invariant probability of action $0$ must sit on $\{v = V\}$, where it would need a translation-invariant probability in the position, which $\mathbb{R}^n$ does not have; on the torus, the normalized measure of $\mathbb{T}^n$ times $\delta_V$ is invariant and has action $0$. (Invariant probabilities on $\mathbb{R}^n \times \mathbb{R}^n$ do exist, such as $\delta_{(0, 0)}$, a rest point; they are not minimizing.) The lift and the projection let the statements evaluate periodic functions on $\mathbb{R}^n$ at points of the torus, and give the Mather set in the lift ([[Mather-Set]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, Definition 7.8, lines 327–333, where $\mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ first appears. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.2; owner's decision 1 of 13 December 2026 puts measures on the real torus.
2. Differences from the book: the book identifies points of $\mathbb{T}^n$ with points of $\mathbb{R}^n$ without comment. Here the identification is explicit, through the half-open cell, so that the lift of a point is a definite point of $\mathbb{R}^n$; for periodic functions the choice of representative does not matter.
3. Vacuity check: these are a type and two maps; the projection of the lift of $(q, v)$ is $(q, v)$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.TorusPhase`, in `PDEBase.Spec.Control.LagrangianFlow`

```lean
PDEBase.Control.TorusPhase (n : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
