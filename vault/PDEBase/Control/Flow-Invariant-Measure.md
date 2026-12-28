---
type: "definition"
title: "Flow-invariant measures"
summary: "A measure μ on 𝕋ⁿ × ℝⁿ is flow invariant for L if every time-t map of the Euler–Lagrange flow on 𝕋ⁿ × ℝⁿ is measurable and preserves μ (Definition 7.8)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Definition 7.8 of Tran", "flow invariant", "def: flow invariant"]
lean: ["PDEBase.Control.IsFlowInvariant"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mu$ be a Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]). Then $\mu$ is **flow invariant** for $L$ if, for every $t \in \mathbb{R}$, the time-$t$ map $\Phi_t$ of the [[Torus-Euler-Lagrange-Flow]] of $L$ is measurable and preserves $\mu$:
$$
\mu(\Phi_t^{-1}(A)) = \mu(A) \quad \text{for every Borel set } A \subseteq \mathbb{T}^n \times \mathbb{R}^n .
$$

## Why it matters

Flow-invariant probability measures are the admissible class of Mather's minimization problem, whose value is $-\overline{H}(0)$ ([[Mather-Minimization-Flow-Invariant]]) and whose minimizers are the Mather measures ([[Mather-Measure]]). Every invariant probability measure with integrable speed is closed ([[Flow-Invariant-Measure-Closed]]), which leads to Mañé's relaxed problem.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.8, label `def: flow invariant`, `chapter-weakkam.tex`, lines 327–333. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.3.
2. Differences from the book:
   - The book asks for a Radon probability measure with $\int \psi(\Phi_t)\, d\mu = \int \psi\, d\mu$ for every bounded continuous $\psi$. Here the invariance is that every $\Phi_t$ is measure preserving, which includes measurability of $\Phi_t$, and probability is asked separately where it is used. For finite measures the two are equivalent for a periodic Tonelli Lagrangian ([[Flow-Invariant-Measure-Integral-Characterization]]). The book's form would let Lean's value $0$ for the integral of a non-measurable $\psi \circ \Phi_t$ count as invariance; this form cannot.
   - Every finite Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$, a Polish space, is Radon, so "Radon" adds nothing.
3. Vacuity check: for $L(x, v) = \frac12\lvert v - V\rvert^2$ the product of the normalized measure of $\mathbb{T}^n$ ([[Torus-Measure]]) and $\delta_V$ is invariant, while $\delta_{([0], V)}$ is not when $V \ne 0$. The flow is not the identity because Euler–Lagrange curves exist ([[Euler-Lagrange-Curve-Existence-Uniqueness]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsFlowInvariant`, in `PDEBase.Spec.Control.MatherMeasures`

```lean
PDEBase.Control.IsFlowInvariant {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (μ : MeasureTheory.Measure (PDEBase.Control.TorusPhase n)) : Prop
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
