---
type: "definition"
title: "The Euler–Lagrange flow"
summary: "Φ_t(x, v) = (γ(t), γ'(t)) where γ is the Euler–Lagrange curve of L with γ(0) = x and γ'(0) = v; the identity where no such curve exists, which does not happen for a periodic Tonelli Lagrangian."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: ["Euler–Lagrange flow", "Φ_t"]
lean: ["PDEBase.Control.eulerLagrangeFlow"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. For $t \in \mathbb{R}$ and $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$, the **Euler–Lagrange flow** of $L$ is
$$
\Phi_t(x, v) = (\gamma(t), \gamma'(t)),
$$
where $\gamma$ is an [[Euler-Lagrange-Curve]] of $L$ with $\gamma(0) = x$ and $\gamma'(0) = v$, chosen by the axiom of choice if there are several; if there is none, $\Phi_t(x, v) = (x, v)$.

## Why it matters

The flow is the dynamics of Mather theory: Mather measures are the probability measures invariant under it that minimize the action ([[Flow-Invariant-Measure]], [[Mather-Measure]]), and the Lipschitz graph theorem says that the Mather set is a graph over its projection on which the flow is calibrated ([[Mather-Set-Calibrated]]). For a periodic Tonelli Lagrangian the curves exist and are unique ([[Euler-Lagrange-Curve-Existence-Uniqueness]]), so the default value and the choice never matter; the flow is then a continuous group action ([[Euler-Lagrange-Flow-Group-Law]], [[Euler-Lagrange-Flow-Continuous]]) commuting with integer translations ([[Euler-Lagrange-Flow-Periodic]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 314–324, which defines $\Phi_t$ from the solution of `eq: EL initial value`. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1.
2. Differences from the book:
   - The book takes for granted that the initial value problem has exactly one solution on $\mathbb{R}$. The definition does not assume it: it picks a solution when one exists and is the identity otherwise. Existence and uniqueness are the separate target [[Euler-Lagrange-Curve-Existence-Uniqueness]], stated before every statement about invariant measures, since with the identity as flow every measure would be invariant.
   - The flow is defined on $\mathbb{R}^n \times \mathbb{R}^n$; the book's flow on $\mathbb{T}^n \times \mathbb{R}^n$ is [[Torus-Euler-Lagrange-Flow]]. It is a plain function, not a Mathlib `Flow`, which would bundle continuity and the group law as proofs.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi_t(x, v) = (x + tv, v)$, which is not the identity for $v \ne 0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.eulerLagrangeFlow`, in `PDEBase.Spec.Control.LagrangianFlow`

```lean
PDEBase.Control.eulerLagrangeFlow {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
  (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
