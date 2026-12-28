---
type: "definition"
title: "Superlinear growth"
summary: "A function L on ℝⁿ grows superlinearly if L(q)/|q| tends to +∞ as |q| tends to ∞."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.Superlinear"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer. A function $L : \mathbb{R}^n \to \mathbb{R}$ has **superlinear growth** if
$$
\lim_{\lvert q \rvert \to \infty} \frac{L(q)}{\lvert q \rvert} = +\infty,
$$
that is, for every $M \in \mathbb{R}$ there is $R \in \mathbb{R}$ such that $L(q) / \lvert q \rvert \ge M$ for every $q \in \mathbb{R}^n$ with $\lvert q \rvert \ge R$.

## Why it matters

Superlinear growth of the Lagrangian makes the infimum in the [[Hopf-Lax-Function|Hopf–Lax function]] finite and attained, and it is the growth condition under which the Legendre transform of a convex Lagrangian is finite.

## Proof idea

This is a definition.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §3.3.2, condition (19).

The limit is along the filter of sets $\{q : \lvert q \rvert \ge R\}$, which is the meaning of $\lvert q \rvert \to \infty$ in the book. When $n = 0$ every point has norm $0$, so these sets are empty for $R > 0$ and every function on $\mathbb{R}^0$ is superlinear; the book's setting is $n \ge 1$. The definition was moved unchanged from `PDEBase.HamiltonJacobi.HopfLax` to `PDEBase.Spec.HamiltonJacobi.HopfLax` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.Superlinear`, in `PDEBase.Spec.HamiltonJacobi.HopfLax`

```lean
PDEBase.HamiltonJacobi.Superlinear {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
