---
type: "definition"
title: "Trajectory of a controlled ODE"
summary: "A curve y on [0, infinity) solves the controlled ODE y' = b(y, v), y(0) = x, in integral form: y is continuous on [0, infinity), the integrand is integrable on each [0, t], and y(t) = x + integral from 0 to t of b(y(s), v(s))."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.IsControlledTrajectory"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a set (the control set), let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$, let $x \in \mathbb{R}^n$, and let $v : \mathbb{R} \to V$ (a control) and $y : \mathbb{R} \to \mathbb{R}^n$. The curve $y$ is a **trajectory of the controlled ODE**
$$
y'(s) = b(y(s), v(s)) \quad (s > 0), \qquad y(0) = x,
$$
with control $v$, if three conditions hold:

1. $y$ is continuous on $[0, \infty)$;
2. for every $t \ge 0$, the function $s \mapsto b(y(s), v(s))$ is integrable on $[0, t]$;
3. for every $t \ge 0$, $y(t) = x + \int_0^t b(y(s), v(s))\, ds$.

Only the values of $y$ and $v$ on $[0, \infty)$ matter.

## Why it matters

This is the notion of solution of the controlled ODE of Tran's Section 2.1, along which the discounted cost is computed ([[Discounted-Value-Function]]). Under the standing assumptions of that section every measurable control has exactly one trajectory from every point ([[Controlled-ODE-Existence-Uniqueness]]), and trajectories are Lipschitz in time and depend Lipschitz-continuously on the starting point ([[Controlled-ODE-Trajectory-Estimates]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Section 2.1, `chapter2-HJ.tex`, lines 44–72: the ODE labelled `Lec13ODE` and the integral form of a solution at line 71.
2. Differences from the book:
   - The book defines a solution by the integral identity alone, taking the integral for granted. Condition 2 makes the integral a genuine one: Lean's integral of a function that isn't integrable is $0$, and without condition 2 the identity could hold for that reason. Under the book's assumptions ($V$ a compact metric space, $b$ continuous and bounded, $v$ measurable, $y$ continuous) condition 2 holds automatically, by `PDEBase.Control.intervalIntegrable_controlled_rhs`.
   - The book asks the solution to exist on $[0, \infty)$ and to start at $x$; condition 3 at $t = 0$ gives $y(0) = x$. Condition 1, continuity on $[0, \infty)$, also follows from condition 3 and condition 2, and is stated explicitly.
   - The control is a function on $\mathbb{R}$, of which only the restriction to $[0, \infty)$ is used. Measurability of the control is not part of the definition: the value function ([[Discounted-Value-Function]]) asks for it separately.
3. The definition was moved unchanged from `PDEBase.Control.DiscountedValue` to `PDEBase.Spec.Control.DiscountedValue` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Section 2.1.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsControlledTrajectory`, in `PDEBase.Spec.Control.DiscountedValue`

```lean
PDEBase.Control.IsControlledTrajectory.{u_1} {n : ℕ} {V : Type u_1}
  (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
  (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
