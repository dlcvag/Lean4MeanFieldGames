---
type: "definition"
title: "Actions of curves on the torus in free time"
summary: "The set of actions ∫₀ᵗ (L(γ, γ') + c) ds of absolutely continuous curves on the torus from y to x, over all times t > 0, given in the lift as paths ending at x and starting at y + k, k ∈ Z^n."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "aubry-set"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.freeTimeActionValues"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $c \in \mathbb{R}$ and $x, y \in \mathbb{R}^n$. The set of **actions in free time from $y$ to $x$** is the set of real numbers
$$
\int_0^t \bigl(L(\gamma(s), \omega(s)) + c\bigr)\, ds
$$
over all $t > 0$ and all velocities $\omega$ that are admissible for the Cauchy action on $[0, t]$ ending at $x$ (see [[Cauchy-Value-Function]]: $\omega$ is integrable on $[0, t]$ and so is $s \mapsto L(\gamma(s), \omega(s))$), where $\gamma(s) = x + \int_t^s \omega$ is the [[Velocity-Path]] with $\gamma(t) = x$, and such that $\gamma(0) = y + k$ for some $k \in \mathbb{Z}^n$.

## Why it matters

Its infimum is the function $S(x, y)$ of the torus ([[Periodic-Metric-Subsolution-Action-Formula]]), the critical Mañé potential: the PDE definition of $S$ as a supremum over subsolutions ([[Periodic-Metric-Subsolution]]) becomes a minimal cost of travel, which is what the Lagrangian description of the Aubry set uses.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the set in the display `eq: rep of S(x,y)` of Theorem 7.41, `chapter-weakkam.tex`, lines 1787–1794.
2. Differences from the book:
   - The book's curves are $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ with $\gamma(0) = y$, $\gamma(t) = x$. A curve on $\mathbb{T}^n$ is given by its lift, which ends at the chosen lift $x$ of the endpoint and starts at some lift $y + k$ of the starting point. Absolutely continuous curves are the paths of integrable velocities ([[Velocity-Path]]), the reading of finding `TRAN-DEF-2-22-AC`.
   - The integrability of the action integrand is required, as in [[Cauchy-Value-Function]], so that a curve of infinite action is not counted with Lean's value $0$.
   - The level $c$ is a parameter; the book has $\overline{H}(0)$, and the theorems take $c$ to be a [[Cell-Constant]] at $0$.
   - The book takes an infimum of the set; the set itself is the definition, and statements use "greatest lower bound", so that an empty or unbounded set has no junk infimum (owner's decision 4 of 13 December 2026).
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.freeTimeActionValues`, in `PDEBase.Spec.HamiltonJacobi.AubrySetLoops`

```lean
PDEBase.HamiltonJacobi.freeTimeActionValues {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
  (x y : EuclideanSpace ℝ (Fin n)) : Set ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
