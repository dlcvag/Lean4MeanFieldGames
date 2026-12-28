---
type: "definition"
title: "Mather measures"
summary: "A probability measure μ on 𝕋ⁿ × ℝⁿ is a Mather measure of L if it is flow invariant, L is μ-integrable, and ∫ L dμ ≤ ∫ L dν for every flow-invariant probability measure ν with L ν-integrable (Definition 7.11)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Definition 7.11 of Tran", "Mather measure", "minimizing measure"]
lean: ["PDEBase.Control.IsMatherMeasure"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]). Then $\mu$ is a **Mather measure** of $L$ if

1. $\mu$ is a [[Flow-Invariant-Measure]] for $L$,
2. the [[Torus-Lagrangian]] of $L$ is $\mu$-integrable, and
3. for every flow-invariant probability measure $\nu$ on $\mathbb{T}^n \times \mathbb{R}^n$ for which the Lagrangian is $\nu$-integrable,
$$
\int L \, d\mu \le \int L \, d\nu .
$$

## Why it matters

Mather measures are the minimizers of Mather's problem, whose value is $-\overline{H}(0)$ ([[Mather-Minimization-Flow-Invariant]]); their supports make up the [[Mather-Set]], on which every solution of the cell problem is calibrated, differentiable, and has a Lipschitz gradient ([[Mather-Set-Calibrated]], [[Lipschitz-Graph-Theorem]]). They can also be found by Mañé's linear relaxation ([[Closed-Minimizing-Is-Mather]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.11, `chapter-weakkam.tex`, lines 411–423: "each measure that minimizes `eq: H bar at 0 Mather`". The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.5.
2. Differences from the book:
   - The definition does not mention $\overline{H}(0)$: a Mather measure minimizes, as in the book, and Theorem 7.9 says the minimum is $-\overline{H}(0)$.
   - Measures for which $L$ is not integrable are left out of the comparison. A Tonelli Lagrangian is bounded below, so such measures have $\int L = +\infty$ and cannot lower the infimum; keeping them would compare against Lean's value $0$ for a non-integrable integral.
3. Vacuity check: for a [[Periodic-Tonelli-Lagrangian]] Mather measures exist, by Theorem 7.9 ([[Mather-Minimization-Flow-Invariant]]), whose minimum is attained. For $L(x, v) = \frac12\lvert v\rvert^2$ the measure $\delta_{([0], 0)}$ is a Mather measure and $\delta_{([0], e_1)}$ is not invariant.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsMatherMeasure`, in `PDEBase.Spec.Control.MatherMeasures`

```lean
PDEBase.Control.IsMatherMeasure {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (μ : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)) : Prop
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
