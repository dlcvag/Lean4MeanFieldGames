---
type: "definition"
title: "Discounted cost and value function of a control problem"
summary: "The discounted cost J(x, v) = integral over [0, infinity) of exp(-lambda s) f(y(s), v(s)) along the trajectory from x, and the value function u(x), the infimum of J over measurable controls and their trajectories."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.discountedValue", "PDEBase.Control.discountedCost"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a set with a $\sigma$-algebra, let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ and $f : \mathbb{R}^n \times V \to \mathbb{R}$, and let $\lambda \in \mathbb{R}$.

For a curve $y : \mathbb{R} \to \mathbb{R}^n$ and a control $v : \mathbb{R} \to V$, the **discounted cost** is
$$
J(y, v) = \int_{[0, \infty)} e^{-\lambda s} f(y(s), v(s))\, ds,
$$
a Lebesgue integral, with Lean's value $0$ when the integrand is not integrable on $[0, \infty)$.

The **discounted value function** is, for $x \in \mathbb{R}^n$,
$$
u(x) = \inf \bigl\{ J(y, v) \,:\, v : \mathbb{R} \to V \text{ measurable},\ y \text{ a [[Controlled-Trajectory|trajectory]] of } y' = b(y, v) \text{ from } x \bigr\},
$$
the infimum of a set of real numbers, with Lean's value $0$ when that set is empty or not bounded below.

The value is the book's only when $V$ is a metric space with its Borel sets, as in every result about $u$: for another $\sigma$-algebra on $V$, a measurable control can give a cost integrand that is not Lebesgue measurable, whose cost is then Lean's $0$.

## Why it matters

This is the value function of the infinite-horizon discounted control problem of Tran's Section 2.1. It satisfies the dynamic programming principle ([[Discounted-Value-DPP]]), is bounded and Hölder or Lipschitz continuous ([[Discounted-Value-Regularity]]), and is a viscosity solution of $\lambda u + H(x, Du) = 0$ with the [[Control-Hamiltonian]] ([[Discounted-Value-Viscosity-Solution]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Section 2.1, `chapter2-HJ.tex`: the cost functional at lines 108–113 and the value function, labelled `value function u`, at lines 130–136.
2. Differences from the book:
   - The book writes $J(x, v)$ and takes the infimum over controls $v$ only, the trajectory $y_{x,v}$ being the unique solution from $x$. The definition takes the infimum over pairs $(v, y)$ of a measurable control and a trajectory from $x$ with that control. Under the book's assumptions each control has exactly one trajectory ([[Controlled-ODE-Existence-Uniqueness]]), so the two infima are over the same numbers.
   - Junk values. With $V$ a metric space with its Borel sets, $\lambda > 0$, $f$ continuous and bounded by $C$, $v$ measurable and $y$ continuous, the integrand is integrable and $|J| \le C/\lambda$ (`PDEBase.Control.integrableOn_discountedCost`, `PDEBase.Control.abs_discountedCost_le`), so the cost is a genuine integral; the set of costs is then bounded below (`PDEBase.Control.discountedValue_bddBelow`), and nonempty once some trajectory exists, so the infimum is genuine. Every theorem about $u$ assumes these hypotheses. For $\lambda \le 0$ or unbounded $f$ the definition can take the junk value $0$.
   - The Borel hypothesis on $V$ is needed, not only measurability of $v$. Take $V = \{0, 1\}$ with the trivial $\sigma$-algebra, $n = 1$, $b = 0$, $\lambda = 1$, $f(z, a) = 1 + a$, and $v$ the indicator of a set that is not Lebesgue measurable. Every map into $V$ is then measurable, the integrand $e^{-s}(1 + v(s))$ is not Lebesgue measurable, so its cost is Lean's $0$, while every genuine cost is at least $1$: this control lowers the infimum from $1$ to $0$. The definition is kept general, as a definition, and every result about it assumes a metric $V$ with its Borel sets, the book's setting.
   - The definition lets the control set $V$ carry any $\sigma$-algebra; the book takes a compact metric space with its Borel sets, which is the setting of every result about $u$ (see the previous item).
3. The definitions were moved unchanged from `PDEBase.Control.DiscountedValue` to `PDEBase.Spec.Control.DiscountedValue` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Section 2.1.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.discountedValue`, in `PDEBase.Spec.Control.DiscountedValue`

```lean
PDEBase.Control.discountedValue.{u_1} {n : ℕ} {V : Type u_1} [MeasurableSpace V]
  (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
  (f : EuclideanSpace ℝ (Fin n) → V → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
