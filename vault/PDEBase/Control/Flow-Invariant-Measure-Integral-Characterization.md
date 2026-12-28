---
type: "theorem"
title: "Flow invariance tested on bounded continuous functions"
summary: "For a periodic Tonelli Lagrangian and a finite measure μ on 𝕋ⁿ × ℝⁿ, μ is flow invariant if and only if ∫ ψ(Φ_t) dμ = ∫ ψ dμ for every bounded continuous ψ and every t: Definition 7.8 as printed."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Definition 7.8 of Tran, as printed"]
lean: ["PDEBase.Control.isFlowInvariant_iff_integral"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-CH7-FLOW-INVARIANT-INTEGRAL"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $\mu$ be a finite Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]). Write $\Phi_t$ for the [[Torus-Euler-Lagrange-Flow]] of $L$. Then $\mu$ is a [[Flow-Invariant-Measure]] for $L$ if and only if, for every $t \in \mathbb{R}$ and every bounded continuous $\psi : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$,
$$
\int \psi(\Phi_t(q, v)) \, d\mu(q, v) = \int \psi \, d\mu .
$$

## Why it matters

It connects the definition used here, measure preservation, with the book's Definition 7.8, so that the book's arguments, which test invariance on bounded continuous functions (the limit of time averages in Theorem 7.9), apply to [[Flow-Invariant-Measure]].

## Proof idea

By [[Euler-Lagrange-Flow-Periodic]] and [[Euler-Lagrange-Flow-Continuous]] each $\Phi_t$ is continuous on $\mathbb{T}^n \times \mathbb{R}^n$, hence measurable, and $\int \psi \circ \Phi_t \, d\mu = \int \psi \, d(\Phi_t)_\# \mu$. Two finite Borel measures on a metric space that integrate every bounded continuous function alike are equal.

## Fidelity

1. Project lemma for Tran (2021), Definition 7.8, label `def: flow invariant`, `chapter-weakkam.tex`, lines 327–333. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.3, names it.
2. Differences from the book: The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. Probability is weakened to finiteness, which is all the argument needs.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$, $\delta_{([0], 0)}$ satisfies both sides and $\delta_{([0], e_1)}$ neither.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isFlowInvariant_iff_integral`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isFlowInvariant_iff_integral {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (μ : MeasureTheory.Measure (PDEBase.Control.TorusPhase n)) [MeasureTheory.IsFiniteMeasure μ] :
  PDEBase.Control.IsFlowInvariant L μ ↔
    ∀ (t : ℝ) (ψ : BoundedContinuousFunction (PDEBase.Control.TorusPhase n) ℝ),
      ∫ (q : PDEBase.Control.TorusPhase n), ψ (PDEBase.Control.torusEulerLagrangeFlow L t q) ∂μ =
        ∫ (q : PDEBase.Control.TorusPhase n), ψ q ∂μ
```

**Proof record:** [[Flow-Invariant-Measure-Integral-Characterization.proof]]

## Lean dependencies

- [[Flow-Invariant-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
