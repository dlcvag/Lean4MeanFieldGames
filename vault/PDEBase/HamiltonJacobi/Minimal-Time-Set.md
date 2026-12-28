---
type: "definition"
title: "Times in which a point can be reached from a set at bounded speed"
summary: "For a speed a, a set K and a point x, the set of times t > 0 for which there is an absolutely continuous path γ on [0, t] from K to x with |γ'(s)| ≤ a(γ(s)) for almost every s."
tags: ["pde", "hamilton-jacobi", "front-propagation", "optimal-control"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.minimalTimeSet"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $a : \mathbb{R}^n \to \mathbb{R}$, let $K \subseteq \mathbb{R}^n$ and let $x \in \mathbb{R}^n$. The **minimal time set** is the set of $t > 0$ for which there is a path $\gamma : \mathbb{R} \to \mathbb{R}^n$, absolutely continuous on $[0, t]$, with $\gamma(0) \in K$, $\gamma(t) = x$, and
$$
\lvert \gamma'(s) \rvert \le a(\gamma(s)) \qquad \text{for almost every } s \in (0, t).
$$
Here $\gamma'(s)$ is the derivative of $\gamma$ at $s$, which exists for almost every $s$.

## Why it matters

Its infimum is the minimal time to reach $x$ from $K$ under the speed limit $a$, which is the maximal solution of the front propagation problem $a(x)\lvert Du \rvert = 1$ ([[Front-Propagation-Minimal-Time]], Theorem 2.49, and [[Front-Propagation-Minimal-Time-From-Set]], Theorem 2.54).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the sets inside the infima of Theorem 2.49 (`chapter2-HJ.tex`, lines 1888–1895, with $K = \{0\}$) and Theorem 2.54 (lines 1974–1982).
2. Differences from the book: none in substance. Absolute continuity is Mathlib's `AbsolutelyContinuousOnInterval` on $[0, t]$; the theorems state the formula as "$m_1$ is the greatest lower bound of this set", with no convention for an empty set.
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these sets.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.minimalTimeSet`, in `PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.minimalTimeSet {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
  (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
