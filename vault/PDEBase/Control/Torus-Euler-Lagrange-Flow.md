---
type: "definition"
title: "The Euler–Lagrange flow on the phase space of the torus"
summary: "The book's flow Φ_t on 𝕋ⁿ × ℝⁿ: lift a point to ℝⁿ × ℝⁿ, apply the Euler–Lagrange flow, and project back."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: ["Φ_t on the torus"]
lean: ["PDEBase.Control.torusEulerLagrangeFlow"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $t \in \mathbb{R}$. The **Euler–Lagrange flow on the phase space of the torus** maps a point of $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) to the projection of $\Phi_t(x, v)$, where $(x, v)$ is its lift to $\mathbb{R}^n \times \mathbb{R}^n$ and $\Phi_t$ is the [[Euler-Lagrange-Flow]] of $L$.

## Why it matters

It is the flow under which the measures of Definition 7.8 are invariant ([[Flow-Invariant-Measure]]). For a periodic Tonelli Lagrangian the flow on $\mathbb{R}^n \times \mathbb{R}^n$ commutes with integer translations ([[Euler-Lagrange-Flow-Periodic]]), so this map does not depend on the representative chosen by the lift, is continuous, and is a group action on $\mathbb{T}^n \times \mathbb{R}^n$.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 320–324, where $\Phi_t$ is used on $\mathbb{T}^n \times \mathbb{R}^n$. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.2.
2. Differences from the book: the book does not say how its flow on $\mathbb{R}^n \times \mathbb{R}^n$ passes to the torus; here it is lift, flow, project. The lift is only measurable, so the continuity of this map is a consequence of [[Euler-Lagrange-Flow-Periodic]] and [[Euler-Lagrange-Flow-Continuous]], not of the definition.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ it maps $(q, v)$ to $(q + tv, v)$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.torusEulerLagrangeFlow`, in `PDEBase.Spec.Control.LagrangianFlow`

```lean
PDEBase.Control.torusEulerLagrangeFlow {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
  (q : PDEBase.Control.TorusPhase n) : PDEBase.Control.TorusPhase n
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
