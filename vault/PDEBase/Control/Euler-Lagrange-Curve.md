---
type: "definition"
title: "Euler–Lagrange curves"
summary: "A C¹ curve γ on ℝ is an Euler–Lagrange curve of L if, at every time t, the momentum s ↦ D_vL(γ(s), γ'(s)) is differentiable with derivative D_xL(γ(t), γ'(t))."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: ["Euler–Lagrange equation", "eq: EL initial value"]
lean: ["PDEBase.Control.IsEulerLagrangeCurve"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, with position and velocity gradients $D_x L$ and $D_v L$ ([[Lagrangian-Gradients]]). A curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ is an **Euler–Lagrange curve of $L$** if

1. $\gamma$ is continuously differentiable on $\mathbb{R}$, and
2. for every $t \in \mathbb{R}$ the function $s \mapsto D_v L(\gamma(s), \gamma'(s))$ is differentiable at $t$, with
$$
\frac{d}{dt} D_v L(\gamma(t), \gamma'(t)) = D_x L(\gamma(t), \gamma'(t)).
$$

## Why it matters

These are the solutions of the Euler–Lagrange equations on the whole line, the orbits of the [[Euler-Lagrange-Flow]] on which the invariant measures of Mather theory live ([[Flow-Invariant-Measure]]). For a [[Periodic-Tonelli-Lagrangian]] each initial position and velocity determines exactly one of them ([[Euler-Lagrange-Curve-Existence-Uniqueness]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the equation of `eq: EL initial value`, `chapter-weakkam.tex`, lines 314–319. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1, which the owner accepted on 13 December 2026.
2. Differences from the book:
   - The book writes the equation for a solution on $\mathbb{R}$ without naming its regularity. Here the curve is $C^1$ and the momentum is differentiable, which is the weakest reading in which both sides make sense; the equation is not expanded into a second-order system, which needs $D^2_{vv} L$ invertible and is only continuous when $L$ is $C^2$.
   - The gradients are `gradient` in Lean, which is $0$ where the function is not differentiable; for the $C^2$ Lagrangians of every statement that use this definition this does not arise.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ the Euler–Lagrange curves are the lines $\gamma(t) = x + tv$, and $\gamma(t) = t^2 e_1$ is not one, so the definition separates curves.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsEulerLagrangeCurve`, in `PDEBase.Spec.Control.LagrangianFlow`

```lean
PDEBase.Control.IsEulerLagrangeCurve {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
