---
type: "definition"
title: "Closed (holonomic) measures"
summary: "A measure ν on 𝕋ⁿ × ℝⁿ is closed if the speed |v| is ν-integrable and ∫ v · Dφ(x) dν(x, v) = 0 for every C¹ periodic function φ: the book's class 𝓕 of holonomic measures."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["holonomic measure", "closed measure", "the class 𝓕 of Tran"]
lean: ["PDEBase.Control.IsClosedMeasure"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $\nu$ be a Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]). Then $\nu$ is **closed** if

1. the speed is integrable: $\int \lvert v\rvert \, d\nu(q, v) < \infty$, and
2. for every continuously differentiable $\mathbb{Z}^n$-periodic $\varphi : \mathbb{R}^n \to \mathbb{R}$ ([[Smooth-Periodic-Function]]),
$$
\int_{\mathbb{T}^n \times \mathbb{R}^n} v \cdot D\varphi(x) \, d\nu(q, v) = 0,
$$
where $x$ is the representative of $q$ in the half-open unit cell.

## Why it matters

The closedness constraint is linear and does not depend on $L$, unlike flow invariance. Mañé's relaxed problem minimizes $\int L\, d\nu$ over closed probability measures; it has the same value $-\overline{H}(0)$ as Mather's problem ([[Mather-Minimization-Closed-Measures]]), and its minimizers are Mather measures ([[Closed-Minimizing-Is-Mather]]). Invariant measures with integrable speed are closed ([[Flow-Invariant-Measure-Closed]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, the class $\mathcal{F}$ of holonomic measures in the subsection "A relaxed problem", lines 610–619. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.4; owner's decision 3 of 13 December 2026.
2. Differences from the book:
   - The integrability of $\lvert v\rvert$ is not printed. Without it the integral in the constraint need not exist, and in Lean a non-integrable integrand has integral $0$, so every measure with $\int \lvert v\rvert\, d\nu = \infty$ would be closed. Every measure of finite action has the integrability, since a Tonelli Lagrangian grows quadratically, so the minimization problems are unchanged.
   - Probability is asked separately, where it is used. $C^1(\mathbb{T}^n)$ is read as $C^1$ periodic functions on $\mathbb{R}^n$.
3. Vacuity check: $\delta_{([0], 0)}$ is closed, and $\delta_{([0], e_1)}$ is not (take $\varphi(x) = \sin 2\pi x_1$, for which $e_1 \cdot D\varphi(0) = 2\pi$).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsClosedMeasure`, in `PDEBase.Spec.Control.MatherMeasures`

```lean
PDEBase.Control.IsClosedMeasure {n : ℕ} (ν : MeasureTheory.Measure (PDEBase.Control.TorusPhase n)) :
  Prop
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
