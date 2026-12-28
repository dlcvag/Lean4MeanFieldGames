---
type: "definition"
title: "Lax–Oleinik semigroup"
summary: "T_t u0(x) is the infimum, over absolutely continuous curves gamma on [0, t] ending at x, of the action of L along gamma plus u0(gamma(0)): the value function of the Cauchy problem as an operator on initial data."
tags: ["calculus-of-variations", "optimal-control", "hamilton-jacobi", "weak-kam"]
aliases: ["backward Lax–Oleinik semigroup"]
lean: ["PDEBase.Control.laxOleinikSemigroup"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $u_0 : \mathbb{R}^n \to \mathbb{R}$. For $t \in \mathbb{R}$ and $x \in \mathbb{R}^n$,
$$
T_t^- u_0(x) = u(x, t),
$$
where $u$ is the value function of the Cauchy problem of [[Cauchy-Value-Function]]:
$$
u(x, t) = \inf\Bigl\{ \int_0^t L(\gamma(s), \gamma'(s)) \, ds + u_0(\gamma(0)) \Bigr\},
$$
the infimum over the curves $\gamma(s) = x - \int_s^t \omega$ ending at $\gamma(t) = x$ whose velocity $\omega$ is integrable on $[0, t]$ and along which $s \mapsto L(\gamma(s), \omega(s))$ is integrable. The family $\{T_t^-\}_{t \ge 0}$, acting on functions $u_0$, is the *Lax–Oleinik semigroup*.

## Why it matters

The Lax–Oleinik semigroup is the solution operator of $u_t + H(x, Du) = 0$ written through optimal control, and it is the main tool of the Lagrangian approach to weak KAM theory in Chapter 7 of Tran's book: Fathi's weak KAM theorem finds a function $v_-$ and a constant $c$ with $T_t^- v_- + ct = v_-$ for all $t \ge 0$. Its basic properties are in [[Lax-Oleinik-Semigroup-Properties]].

## Behaviour

$T_0^- u_0 = u_0$. Under the periodic Tonelli assumption of Appendix D and for $u_0$ continuous and $\mathbb{Z}^n$-periodic, $T_t^- u_0$ is again continuous and $\mathbb{Z}^n$-periodic for every $t \ge 0$, so $T_t^-$ acts on $C(\mathbb{T}^n)$, and the infimum is attained (Appendix D of the book). For $L(y, v) = \tfrac12 \lvert v \rvert^2$, $T_t^- u_0$ is the Hopf–Lax formula $\inf_y \bigl( u_0(y) + \lvert x - y \rvert^2 / (2t) \bigr)$.

## Fidelity

Tran (2021), Definition 7.3, `chapter-weakkam.tex`, lines 161–168. The book defines $T_t^- u_0(x) = u(x, t)$ as the infimum over $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ with $\gamma(t) = x$, for $u_0 \in C(\mathbb{T}^n)$ and $t \ge 0$. Differences:

- The definition is literally `cauchyValue L u₀ x t`, the value function of Definition 2.22 ([[Cauchy-Value-Function]]), with the time argument moved first, so everything said in that note about the admissible class (integrable velocities, with the Lagrangian integrable along the curve) and about junk values applies here.
- **Curves in $\mathbb{R}^n$.** The book's curves are in the torus; the Lean's are in $\mathbb{R}^n$, and $L$, $u_0$ are functions on $\mathbb{R}^n$. For $L$ periodic in $y$ and $u_0$ periodic, a curve in $\mathbb{T}^n$ and its lifts have the same action and the same initial cost, so the two infima agree.
- **Absolutely continuous curves** are represented as $x - \int_s^t \omega$ with $\omega \in L^1(0, t)$; the extra requirement that $L$ be integrable along the curve excludes only curves of infinite action, which do not change the infimum when $L$ is bounded below.
- The definition is stated for every real $t$; the book uses $t \ge 0$, and so do the results ([[Lax-Oleinik-Semigroup-Properties]]).
- The definition was moved unchanged into `PDEBase.Spec.Control.LaxOleinikSemigroup` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: the definition is an infimum of real numbers, taken as `sInf`, which is Lean's $0$ for an empty set or one unbounded below. For $t \ge 0$ the set is nonempty (the constant curve at $x$ is admissible whenever $L(x, 0)$ is finite, which it always is), and it is bounded below when $L$ and $u_0$ are bounded below, as under the periodic Tonelli assumption with $u_0$ continuous and periodic; the results are stated there, so the junk value does not arise in them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.laxOleinikSemigroup`, in `PDEBase.Spec.Control.LaxOleinikSemigroup`

```lean
PDEBase.Control.laxOleinikSemigroup {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
  (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
