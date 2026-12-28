---
type: "definition"
title: "Fixed-endpoint value of the action"
summary: "For T > 0, V(x0) is the infimum of the action over L^2 velocities with integrable action whose path goes from x0 to x1 in R^n in time T."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.fixedEndpointValue"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $T > 0$ and $x_0, x_1 \in \mathbb{R}^n$, the **fixed-endpoint value** is
$$
V(x_0) = \inf \Bigl\{ A_T(x_0, \omega) : \omega \in L^2(0, T),\ \gamma(T) = x_1,\ s \mapsto L(\gamma(s), \omega(s)) \text{ integrable on } [0, T] \Bigr\},
$$
with the action $A_T$ of [[Periodic-Lagrangian-Action]] and the path $\gamma$ of $\omega$ from $x_0$ ([[Velocity-Path]]). Both endpoints are fixed in $\mathbb{R}^n$: $\gamma(0) = x_0$ and $\gamma(T) = x_1$.

## Why it matters

It is the function $V$ of Lemma D.2, whose lower semicontinuity ([[Fixed-Endpoint-Value-Lower-Semicontinuous]]) gives the existence of minimizers with an initial cost ([[Periodic-Action-Minimizer-Initial-Cost]]).

## Behaviour

For a [[Periodic-Tonelli-Lagrangian]] and $T > 0$ the set is not empty: the constant velocity $(x_1 - x_0)/T$ belongs to it, since the action integrand of every $L^2$ velocity is then integrable. Its actions are bounded below by $-KT$, so the infimum is a real number. For a Lagrangian that is not bounded below, the infimum of a set of reals not bounded below is Mathlib's junk value $0$, and so is the infimum of the empty set, which is the case for $T = 0$ and $x_0 \ne x_1$. The value has no meaning for $T \le 0$; every theorem assumes $L$ Tonelli and $T > 0$.

## Fidelity

Tran (2021), Lemma D.2, `appendix-minimizers.tex`, lines 59–66, with $T > 0$ and $x_1 \in \mathbb{T}^n$ fixed at line 39. Moved from `PDEBase.Control.PeriodicActionMinimizers` to `PDEBase.Spec.Control.PeriodicTonelli` on 11 December 2026, and changed on 12 December 2026 to require an integrable action, after Antigravity's audit found that a velocity of infinite action counted with Lean's value $0$ for a non-integrable integral, which made the value $0$ for $L(y, v) = \lvert v \rvert^4 + 1$ (`docs/SPEC_CHANGES.md`).

Differences:

- **Both endpoints fixed in $\mathbb{R}^n$.** The book's $V$ is on the torus (misprint 20 of `paper_registry/misprints/Tran2021.md` concerns the statement of Lemma D.2 alone, which uses $x_1$ without introducing it). Here both endpoints are points of $\mathbb{R}^n$, lifts of the torus points, so $V$ is the infimum over one homotopy class of paths, and the book's torus value at the class of $x_0$ is $\inf_{k \in \mathbb{Z}^n} V(x_0 + k)$, the infimum of this one over the lifts of $x_0$. For example, for $n = 1$, $T = 1$, $L(y, v) = \tfrac12 v^2$, $x_0 = 0$ and $x_1 = 1$, this value is $\tfrac12$ and the torus value is $0$.
- **$L^2$ velocities with integrable action in place of absolutely continuous curves.** For a Tonelli Lagrangian, an absolutely continuous path has finite action exactly when its velocity is in $L^2$ and its action integrand is integrable (by the quadratic lower bound, see [[Action-Minimizer]]), and paths of infinite action do not change an infimum that is finite, so the infima agree.

Vacuity check: the junk values are discussed above and are excluded by the hypotheses of every theorem.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.fixedEndpointValue`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.fixedEndpointValue {n : ℕ} (L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ)
  (T : ℝ) (x₀ x₁ : PDEBase.Control.Euc n) : ℝ
```

## Lean dependencies

- [[Velocity-Path]]
<!-- generated:end -->
