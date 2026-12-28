---
type: "definition"
title: "Lower and upper values of a differential game"
summary: "The lower value V(t, x) is the infimum over non-anticipating strategies beta of player II of the supremum over measurable controls a of the payoff C_{x,t}(a, beta[a]); the upper value U(t, x) is the supremum over strategies alpha of player I of the infimum over controls b of C_{x,t}(alpha[b], b)."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.lowerGameValue", "PDEBase.Control.upperGameValue"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be sets with $\sigma$-algebras, let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$, $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$ and $g : \mathbb{R}^n \to \mathbb{R}$, and let $T \in \mathbb{R}$. With $C_{x,t}$ the [[Differential-Game-Trajectory-Payoff|payoff]], the **lower value** and the **upper value** of the game are, for $t \in \mathbb{R}$ and $x \in \mathbb{R}^n$,
$$
V(t, x) = \inf_{\beta} \ \sup_{a} \ C_{x,t}\bigl(a, \beta[a]\bigr), \qquad
U(t, x) = \sup_{\alpha} \ \inf_{b} \ C_{x,t}\bigl(\alpha[b], b\bigr),
$$
where $\beta$ ranges over the [[Non-Anticipating-Strategy|non-anticipating strategies]] of player II on $[t, T]$, $\alpha$ over those of player I, and $a : \mathbb{R} \to A$ and $b : \mathbb{R} \to B$ over measurable controls. Each supremum and infimum is that of a set of real numbers, with Lean's value $0$ when the set is empty or unbounded on the relevant side.

When $(f, h, g)$ satisfy the [[Differential-Game-Data|game assumptions]] with constant $C$, $A$ and $B$ are nonempty compact metric spaces with their Borel $\sigma$-algebras, and $t \le T$, every one of these sets is nonempty (constant controls and strategies exist) and bounded by $C (T - t) + C$, since every payoff is; so $V$ and $U$ are the book's values and satisfy $\lvert V \rvert, \lvert U \rvert \le C (T - t) + C$. Every theorem about them assumes this setting with $0 \le t \le T$.

## Why it matters

In the lower value player II, who minimizes, answers player I's control with a strategy, and in the upper value player I answers player II's. They satisfy the dynamic programming principle ([[Differential-Game-DPP]]), are bounded and Lipschitz ([[Differential-Game-Values-Lipschitz]]), and are the viscosity solutions of the lower and upper Isaacs equations ([[Game-Values-Solve-Isaacs-Equations]]).

## Behaviour

At the final time the game has no duration: $V(T, x) = U(T, x) = g(x)$ (`PDEBase.Control.lowerGameValue_terminal`, `PDEBase.Control.upperGameValue_terminal`). With $f = 0$ and $h = 0$, and $A$ and $B$ nonempty, the trajectory never moves, every payoff equals $g(x)$, and $V(t, x) = U(t, x) = g(x)$ for all $t \le T$. Exchanging the players and negating the payoff turns the lower value into minus the upper value (`PDEBase.Control.lowerGameValue_swap`).

## Fidelity

1. Tran (2021), Section 3.1, `chapter3-HJ.tex`, lines 97–102.
2. Differences from the book:
   - The book writes $V(x, t)$ and $U(x, t)$; here time comes first. The book defines them for $t \in [0, T)$ with $A$ and $B$ compact metric spaces; the definition takes any $t$, $T$ and $\sigma$-algebras, and the theorems restrict to the book's setting, with $0 \le t \le T$ (including $t = T$, where the values are $g$).
   - The book takes $\inf_{\beta \in \Gamma_t} \sup_{a \in \mathcal{A}_t}$ over its strategies and its measurable controls on $[t, T]$; the differences between those and the strategies and controls here are discussed in [[Non-Anticipating-Strategy]] and [[Differential-Game-Trajectory-Payoff]], and do not change the values.
   - **Junk values.** Outside the setting above, for instance with $t > T$, with $A$ or $B$ empty, or with unbounded data, an infimum or supremum can be over an empty or unbounded set and take the value $0$; no theorem uses those cases. The measurability of controls is for the $\sigma$-algebras of $A$ and $B$; the theorems take them Borel.
3. Vacuity check: in the setting above the defining sets are nonempty and bounded, as stated; `PDEBase.Control.abs_lowerGameValue_le` and `PDEBase.Control.abs_upperGameValue_le` give the bound $C (T + 1)$ for $0 \le t \le T$.
4. The definitions were moved unchanged from `PDEBase.Control.DifferentialGame` to `PDEBase.Spec.Control.DifferentialGame` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these lines.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.lowerGameValue`, in `PDEBase.Spec.Control.DifferentialGame`

```lean
PDEBase.Control.lowerGameValue.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2} [MeasurableSpace A]
  [MeasurableSpace B] (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (T t : ℝ)
  (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
