---
type: "definition"
title: "Actions of absolutely continuous paths from a set in free time"
summary: "For a Lagrangian L, a level μ, a set K and a point x, the set of the actions ∫₀ᵗ (L(γ, γ') + μ) ds over t > 0 and absolutely continuous paths γ on [0, t] from K to x along which L(γ, γ') is integrable."
tags: ["pde", "hamilton-jacobi", "optimal-control", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.pathActionSet"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, let $\mu \in \mathbb{R}$, let $K \subseteq \mathbb{R}^n$ and let $x \in \mathbb{R}^n$. The **path action set** is the set of real numbers
$$
\int_0^t \bigl( L(\gamma(s), \gamma'(s)) + \mu \bigr) \, ds
$$
over all $t > 0$ and all paths $\gamma : \mathbb{R} \to \mathbb{R}^n$ that are absolutely continuous on $[0, t]$, with $\gamma(0) \in K$ and $\gamma(t) = x$, such that $s \mapsto L(\gamma(s), \gamma'(s))$ is integrable on $[0, t]$. Here $\gamma'(s)$ is the derivative of $\gamma$ at $s$, which exists for almost every $s \in [0, t]$; where it does not exist, Lean's derivative is $0$, which changes nothing on a set of measure zero.

## Why it matters

Its infimum is the representation formula of the maximal subsolution: with $K = \{0\}$ and $L$ the [[Lagrangian-Of-Hamiltonian]], it is $m_\mu(x)$ ([[Maximal-Subsolution-Action-Formula]], Theorem 2.47), and with a closed set $K$ it is $m_\mu(x, K)$ ([[Maximal-Subsolution-On-Set-Action-Formula]], Theorem 2.53).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the sets inside the infima of Theorem 2.47 (`chapter2-HJ.tex`, lines 1719–1727) and Theorem 2.53 (lines 1960–1969); the same set with $L = \tfrac14\lvert v\rvert^2 + V(x)^2$ in Corollary 2.48 (lines 1812–1826).
2. Differences from the book:
   - The book takes the infimum over $\gamma \in \mathrm{AC}([0, t], \mathbb{R}^n)$ with no integrability condition. The definition leaves out the paths along which $L(\gamma, \gamma')$ is not integrable. Wherever it is used, $L$ is bounded below (for the [[Lagrangian-Of-Hamiltonian]], $L(x, v) \ge -H(x, 0)$), so the action of such a path is $+\infty$ and leaving it out does not change the infimum. Keeping it would give it Lean's value $0$ for the integral, which could lower the infimum.
   - The theorems state the formula as "$m$ is the greatest lower bound of this set", which needs no convention for an empty set or a set unbounded below.
   - Absolute continuity is Mathlib's `AbsolutelyContinuousOnInterval` on $[0, t]$.
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these sets.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.pathActionSet`, in `PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.pathActionSet {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
  (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
