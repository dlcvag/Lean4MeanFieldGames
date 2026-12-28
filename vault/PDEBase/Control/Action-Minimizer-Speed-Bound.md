---
type: "theorem"
title: "Minimizers of the action have uniformly bounded speed"
summary: "For a periodic Tonelli Lagrangian and T > 0, there is C > 0 such that every action minimizer on [0, T] has speed at most C at every time; a form with a bound D on the displacement is proved on the way."
tags: ["calculus-of-variations", "optimal-control", "weak-kam"]
aliases: []
lean: ["PDEBase.Control.minimizer_speed_bound_torus", "PDEBase.Control.minimizer_speed_bound"]
challenge: "Challenges.PDEBase.Control.MinimizerSpeedBound"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, $\theta > 0$, and let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]]: $L \in C^2(\mathbb{R}^n \times \mathbb{R}^n)$, $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic for every $v$, and $\theta \lvert w \rvert^2 \le D^2_{vv} L(y, v)[w, w] \le \theta^{-1} \lvert w \rvert^2$ for all $y, v, w$. Let $T > 0$. For a velocity $\omega$ and $x_0 \in \mathbb{R}^n$, let $\gamma(s) = x_0 + \int_0^s \omega$ be its path ([[Velocity-Path]]), and let $\gamma'(t)$ be the derivative of $\gamma$ within $[0, T]$ (one-sided at the endpoints).

1. **(Lemma 7.2.)** There is $C > 0$, depending only on $L$, $\theta$, $n$ and $T$, such that for every $x_0 \in \mathbb{R}^n$ and every velocity $\omega$ that is an [[Action-Minimizer]] for $L$ on $[0, T]$ from $x_0$,
$$
\lvert \gamma'(t) \rvert \le C \qquad \text{for every } t \in [0, T].
$$
2. **(With a bound on the displacement.)** For every $D \ge 0$ there is $C > 0$, depending only on $L$, $\theta$, $T$ and $D$, such that the same bound holds for every $x_0$ and every action minimizer $\omega$ from $x_0$ with $\lvert \gamma(T) - x_0 \rvert \le D$.

## Why it matters

The speed bound gives compactness of minimizing curves, which is used throughout weak KAM theory: for the Lax–Oleinik semigroup ([[Lax-Oleinik-Semigroup]]), the weak KAM theorem, and the construction of calibrated curves.

## Proof idea

Part 2 follows the book, with the constant made explicit. By Theorem D.6 (`minimizer_regularity`, [[Periodic-Action-Minimizer-Regularity]]), a minimizer is $C^2$, and with $p(t) = D_v L(\gamma(t), \gamma'(t))$ the pair $(\gamma, p)$ solves Hamilton's system and conserves the energy $H(\gamma(t), p(t))$. Comparing the action of $\gamma$ with that of the straight segment between its endpoints, and using the quadratic bounds $\tfrac{\theta}{4} \lvert v \rvert^2 - K \le L(y, v) \le \theta^{-1} \lvert v \rvert^2 + K$, bounds $\int_0^T \lvert \gamma' \rvert^2$ by a constant depending on $D/T$; so the speed, and hence the energy, is bounded at some time $t_0$. Conservation of energy carries the bound to every $t \in [0, T]$, and the quadratic bounds turn an energy bound into a speed bound.

Part 1 follows from part 2 once the displacement of every minimizer is bounded (`minimizer_displacement_bound`). Rounding the coordinates gives $k \in \mathbb{Z}^n$ with $\lvert \gamma(T) + k - x_0 \rvert^2 \le n$. The straight path from $x_0$ to $\gamma(T) + k$ ends at the same point of the torus, so it competes with $\gamma$, and its action is at most $(\theta^{-1} n / T^2 + K) T$. The quadratic lower bound gives $\tfrac{\theta}{4} \int_0^T \lvert \gamma' \rvert^2 \le A_T[\gamma] + KT$, and Cauchy–Schwarz gives $\lvert \gamma(T) - x_0 \rvert^2 \le T \int_0^T \lvert \gamma' \rvert^2$, so $\lvert \gamma(T) - x_0 \rvert \le D$ with $D = \bigl(\tfrac{4T}{\theta} ((\theta^{-1} n / T^2 + K) T + KT)\bigr)^{1/2}$.

## Fidelity

Tran (2021), Lemma 7.2, `chapter-weakkam.tex`, lines 111–145 (statement lines 111–118). The book: under `eq: H weak KAM`, a minimizer $\xi \in \mathrm{AC}([0, T], \mathbb{T}^n)$ of $A_T$ satisfies $\max_{t \in [0, T]} \lvert \xi'(t) \rvert \le C_T$ for some $C_T > 0$. Part 1 is that statement; part 2 is a step of its proof here, which the book does not state. Differences:

- **Assumption on $L$ instead of $H$.** The book assumes $H \in C^2$ with $\theta I \le D^2_{pp} H \le \theta^{-1} I$ and derives the same for $L$ (`eq: L weak KAM`, lines 24–30, after making $\theta$ smaller). The Lean assumes the condition on $L$ directly (the periodic Tonelli assumption of Appendix D, `eq: L Tonelli`), which is what the proof uses.
- **A uniform constant.** The book writes $C_T$, which its proof bounds through the energy in terms of $T$ and the data only; the Lean states that the constant does not depend on the minimizer, which is how the book uses it.
- **Minimizers in the sense of [[Action-Minimizer]]**: lifts to $\mathbb{R}^n$ with $L^2$ velocities, compared with every path from $x_0$ that ends at the same point of the torus. For a periodic Tonelli Lagrangian these are the lifts of the book's minimizers, so part 1 is the book's lemma. Part 2 alone does not cover the torus with a fixed $D$ such as $\sqrt n$: for $n = 1$, $T = 1$ and $L(y, v) = \tfrac12 (v - 10)^2$, the minimizer from $0$ has velocity $10$ and displacement $10$; it is part 1, through `minimizer_displacement_bound`, that bounds the displacement.
- The speed is `derivWithin γ (Icc 0 T) t`, the derivative within $[0, T]$, bounded at every $t \in [0, T]$ including the endpoints. Since $\gamma$ is $C^2$ on $[0, T]$, this is its true one-sided derivative at the endpoints and its derivative inside, so no junk value arises.

Vacuity check: the hypotheses are satisfiable ($L(y, v) = \tfrac12 \lvert v \rvert^2$ with $\theta = \tfrac12$, whose minimizers are the constant velocities $v$ with $\lvert T v \rvert \le \lvert T v + k \rvert$ for every $k \in \mathbb{Z}^n$, see [[Action-Minimizer]]), and the conclusions are not trivial: for that $L$ the minimizer with velocity $v$ has speed $\lvert v \rvert$, which takes every value up to $\sqrt n / (2T)$ (for $v$ a multiple of $(1, \dots, 1)$), so no $C < \sqrt n / (2T)$ works in part 1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MinimizerSpeedBound`

**Lean:** `PDEBase.Control.minimizer_speed_bound_torus`, in `PDEBase.Control.MinimizerSpeedBoundTorus`

```lean
PDEBase.Control.minimizer_speed_bound_torus {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) :
  ∃ C > 0,
    ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      PDEBase.Control.IsActionMinimizer L T x₀ ω →
        ∀ t ∈ Set.Icc 0 T, ‖derivWithin (PDEBase.Control.path x₀ 0 ω) (Set.Icc 0 T) t‖ ≤ C
```

**Proof record:** [[Action-Minimizer-Speed-Bound.proof]]

## Lean dependencies

- [[Action-Minimizer]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Velocity-Path]]
<!-- generated:end -->
