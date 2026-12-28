---
type: "definition"
title: "Minimizer of the action between points of the torus"
summary: "For T > 0, a velocity omega in L^2(0, T) with integrable action is an action minimizer from x0 if its path has action no larger than that of any other such velocity whose path from x0 ends at the same point of the torus."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian", "weak-kam"]
aliases: []
lean: ["PDEBase.Control.IsActionMinimizer"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $T > 0$ and $x_0 \in \mathbb{R}^n$. Paths are described by their velocities ([[Velocity-Path]]): for $\omega : \mathbb{R} \to \mathbb{R}^n$, the path is $\gamma_\omega(s) = x_0 + \int_0^s \omega(\sigma) \, d\sigma$ and its action ([[Periodic-Lagrangian-Action]]) is
$$
A_T[\omega] = \int_0^T L\bigl(\gamma_\omega(s), \omega(s)\bigr) \, ds .
$$
A velocity is admissible if it lies in $L^2(0, T)$, that is, $\omega \in L^2$ on the interval $(0, T]$, and $s \mapsto L(\gamma_\omega(s), \omega(s))$ is integrable on $[0, T]$, so that $A_T[\omega]$ is a finite integral.

The velocity $\omega$ is an *action minimizer* for $L$ on $[0, T]$ from $x_0$ if $\omega$ is admissible and
$$
A_T[\omega] \le A_T[\omega'] \quad \text{for every admissible } \omega' \text{ with } \gamma_{\omega'}(T) - \gamma_\omega(T) \in \mathbb{Z}^n .
$$
Since every path starts at $x_0$, the competitors are the admissible paths that start at $x_0$ and end at the same point of the torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ as $\gamma_\omega$.

## Why it matters

Minimizers of the action are the curves of the Lagrangian (dynamical) side of weak KAM theory in Chapter 7 of Tran's book. For a [[Periodic-Tonelli-Lagrangian]] they are $C^2$, solve the Euler–Lagrange equations and conserve energy (Theorem D.6 of the book, [[Periodic-Action-Minimizer-Regularity]]), and their speed is bounded by a constant depending only on $L$, $\theta$, $n$ and $T$ (Lemma 7.2, [[Action-Minimizer-Speed-Bound]]). The Lax–Oleinik semigroup ([[Lax-Oleinik-Semigroup]]) is an infimum of actions, attained by such minimizers.

## Behaviour

For a [[Periodic-Tonelli-Lagrangian]] ($L \in C^2$, $\mathbb{Z}^n$-periodic in $y$, $\theta I \le D^2_{vv} L \le \theta^{-1} I$), the action integrand of every $L^2$ velocity is integrable, since $L$ grows at most quadratically (`intervalIntegrable_lag_path`), and any absolutely continuous path with integrable action has an $L^2$ velocity, since $L$ grows at least quadratically. A minimizer of the initial-cost problem of Appendix D is an action minimizer (`isActionMinimizer_of_initialCost`). For $L(y, v) = \tfrac12 \lvert v \rvert^2$ the action minimizers are the constant velocities $\omega \equiv v$ with $\lvert T v \rvert \le \lvert T v + k \rvert$ for every $k \in \mathbb{Z}^n$: among paths from $x_0$ to $x_0 + T v + k$ the straight line has the least action, $\lvert T v + k \rvert^2 / (2T)$, and only it. For $n = 1$ and $T = 1$, the velocity $\omega \equiv 1$ is not a minimizer: its path ends at the starting point of the torus, as the constant path does, with action $\tfrac12 > 0$.

## Fidelity

Tran (2021), Definition 7.1, `chapter-weakkam.tex`, lines 102–109, used in Appendix D for Theorem D.6 (`appendix-minimizers.tex`, lines 210–214). The book defines, for $T > 0$, $\xi \in \mathrm{AC}([0, T], \mathbb{T}^n)$ to be a minimizer of $A_T$ if $A_T[\xi] \le A_T[\gamma]$ for all $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma(0) = \xi(0)$ and $\gamma(T) = \xi(T)$. Differences, none of which changes the notion for a [[Periodic-Tonelli-Lagrangian]]:

- **Lifts to $\mathbb{R}^n$.** A curve on the torus starting at the class of $x_0$ is the projection of exactly one path in $\mathbb{R}^n$ starting at $x_0$, and when $L$ is $\mathbb{Z}^n$-periodic in $y$ the two have the same action. Two such paths project to curves with the same endpoint on the torus exactly when their endpoints in $\mathbb{R}^n$ differ by a vector of $\mathbb{Z}^n$, which is the condition on the competitors above. The definition does not itself assume that $L$ is periodic; the results that use it do.
- **$L^2$ velocities with integrable action in place of absolutely continuous curves.** The book's curves are absolutely continuous, that is, $\omega \in L^1$, and their action is a Lebesgue integral that may be $+\infty$. Here the velocity is in $L^2(0, T)$ and the action integrand is required to be integrable. For a Tonelli Lagrangian the quadratic lower bound $L(y, v) \ge \tfrac{\theta}{4} \lvert v \rvert^2 - K$ shows that an absolutely continuous curve has finite action exactly when its velocity is in $L^2$ and its action integrand is integrable. A curve of infinite action is never a book minimizer (the straight path from $x_0$ to the same endpoint has finite action) and never improves on one, so the minimizers are the same. Without the integrability, a velocity of infinite action would count with Lean's value $0$ for a non-integrable integral, which is why it is required, as in `CauchyAdmissible`.
- **$T > 0$** is part of the definition, as in the book.
- $L$ is a function on $\mathbb{R}^n \times \mathbb{R}^n$; the book's $L$ is on $\mathbb{T}^n \times \mathbb{R}^n$, which is the periodic case.
- The definition was moved into `Spec/` (`PDEBase.Spec.Control.PeriodicTonelli`) by the Appendix D notes (`docs/SPEC_CHANGES.md`, 11 December 2026), and on 12 December 2026 it was changed to compare paths with the same endpoint on the torus, to require an integrable action and to require $T > 0$, after Antigravity's audit found that the earlier version fixed the endpoint in $\mathbb{R}^n$ and let a non-integrable action count as $0$ (`docs/SPEC_CHANGES.md`).

Vacuity check: the predicate is satisfiable (the constant velocity $0$ for $L = \tfrac12 \lvert v \rvert^2$, as above) and not always true (for that $L$, the velocity $\omega \equiv 1$ with $n = T = 1$, and every nonconstant velocity). No junk value enters: every action compared is the integral of an integrable function.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsActionMinimizer`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.IsActionMinimizer {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
