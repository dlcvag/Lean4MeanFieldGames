---
type: "definition"
title: "Trajectory and payoff of a differential game"
summary: "For controls a and b, the trajectory solves y(s) = x + integral from t to s of f(y, a, b) on [t, T], and the payoff is the integral from t to T of h(y(s), a(s), b(s)) plus g(y(T))."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.IsGameTrajectory", "PDEBase.Control.gameTrajectory", "PDEBase.Control.gamePayoff"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be sets, let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$, $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$ and $g : \mathbb{R}^n \to \mathbb{R}$, let $t, T \in \mathbb{R}$ and $x \in \mathbb{R}^n$, and let $a : \mathbb{R} \to A$ and $b : \mathbb{R} \to B$ be controls of the two players.

A curve $y : \mathbb{R} \to \mathbb{R}^n$ is a **game trajectory** from $x$ at time $t$ on $[t, T]$ if it is continuous on $[t, T]$ and, for every $s \in [t, T]$, the map $\tau \mapsto f(y(\tau), a(\tau), b(\tau))$ is integrable on $[t, s]$ and
$$
y(s) = x + \int_t^s f(y(\tau), a(\tau), b(\tau))\, d\tau .
$$
The **trajectory** $y_x = y_{x, t, a, b}$ is a chosen game trajectory when one exists, and the constant curve $x$ (Lean's fallback) when none does.

The **payoff** of the pair of controls is
$$
C_{x, t}(a, b) = \int_t^T h\bigl(y_x(s), a(s), b(s)\bigr)\, ds + g\bigl(y_x(T)\bigr),
$$
an oriented interval integral, with Lean's value $0$ for the integral when the integrand is not integrable.

When $(f, h, g)$ satisfy the [[Differential-Game-Data|game assumptions]], $A$ and $B$ are compact metric spaces with their Borel $\sigma$-algebras, $t \le T$, and $a$ and $b$ are measurable, there is exactly one game trajectory on $[t, T]$, so $y_x$ is it; the integrand of the payoff is integrable, and $\lvert C_{x, t}(a, b) \rvert \le C (T - t) + C$. Every theorem about the game assumes this setting.

## Why it matters

The payoff is the quantity that player I maximizes and player II minimizes; the lower and upper values ([[Differential-Game-Values]]) are built from it.

## Behaviour

With $f(x, a, b) = a + b$ for $A = B = [-1, 1]$, the trajectory from $x$ is $y(s) = x + \int_t^s (a + b)$, which stays at $x$ when $b = -a$. Values of $a$ and $b$ outside $[t, T]$ do not matter, and changing the controls on a null set changes neither the trajectory on $[t, T]$ nor the payoff (`PDEBase.Control.gameTrajectory_congr_ae`, `PDEBase.Control.gamePayoff_congr_ae`).

## Fidelity

1. Tran (2021), Section 3.1, `chapter3-HJ.tex`: the controls at lines 30–36, the equation `ODE-game` at lines 41–46, and the payoff at lines 59–62; uniqueness is asserted at line 57.
2. Differences from the book:
   - The book takes controls $a : [t, T] \to A$ and $b : [t, T] \to B$ and identifies controls that agree almost everywhere (line 36); here controls are defined on all of $\mathbb{R}$ and only their values on $[t, T]$ enter, and the results above show that controls agreeing almost everywhere on $[t, T)$ give the same trajectory and payoff.
   - The book writes the equation $y'(s) = f(y(s), a(s), b(s))$ on $(t, T)$ with $y(t) = x$; the definition uses its integral form, which for measurable controls and the book's $f$ is the same thing (an absolutely continuous solution).
   - **Junk values.** Without a trajectory, or with an integrand that is not integrable, the definition falls back to the constant curve or to the integral $0$. This happens for $t > T$ (where the oriented integral is also not the book's), or without the measurability and continuity hypotheses above; no theorem uses those cases. On the measurability: the controls are measurable for the $\sigma$-algebras of $A$ and $B$, and the theorems take them Borel, the book's setting.
3. Vacuity check: under the assumptions above the trajectory exists and is unique (`PDEBase.Control.gameTrajectory_exists_unique`), and the payoff bound is `PDEBase.Control.abs_gamePayoff_le`; for example $f = 0$ gives the constant trajectory $y = x$ and the payoff $\int_t^T h(x, a(s), b(s))\, ds + g(x)$.
4. The definitions were moved unchanged from `PDEBase.Control.DifferentialGame` to `PDEBase.Spec.Control.DifferentialGame` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these lines.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsGameTrajectory`, in `PDEBase.Spec.Control.DifferentialGame`

```lean
PDEBase.Control.IsGameTrajectory.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2}
  (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)) (t T : ℝ)
  (x : EuclideanSpace ℝ (Fin n)) (a : ℝ → A) (b : ℝ → B) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
