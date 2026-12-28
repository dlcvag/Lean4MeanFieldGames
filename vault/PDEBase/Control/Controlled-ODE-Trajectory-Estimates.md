---
type: "theorem"
title: "Lipschitz estimates for trajectories of a controlled ODE"
summary: "Trajectories of y' = b(y, v) with |b| <= C are C-Lipschitz in time, and if b is also C-Lipschitz in space, two trajectories with the same control satisfy |y_x(t) - y_z(t)| <= exp(Ct) |x - z|."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.controlledODE_lipschitz_time", "PDEBase.Control.controlledODE_gronwall_initial"]
challenge: "Challenges.PDEBase.Control.ControlledODE"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a set, let $C \in \mathbb{R}$, let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ satisfy $\Vert b(z, a)\Vert \le C$ for all $z \in \mathbb{R}^n$ and $a \in V$, and let $v : \mathbb{R} \to V$.

(a) Let $x \in \mathbb{R}^n$ and let $y : \mathbb{R} \to \mathbb{R}^n$ be such that, for every $t \ge 0$, the function $s \mapsto b(y(s), v(s))$ is integrable on $[0, t]$ and $y(t) = x + \int_0^t b(y(s), v(s))\, ds$. Then
$$
\Vert y(t) - y(s) \Vert \le C\, |t - s| \qquad \text{for all } t, s \ge 0.
$$

(b) Suppose in addition that $C \ge 0$ and $\Vert b(z_1, a) - b(z_2, a)\Vert \le C \Vert z_1 - z_2 \Vert$ for all $z_1, z_2 \in \mathbb{R}^n$ and $a \in V$. Let $x, z \in \mathbb{R}^n$ and let $y_x, y_z : \mathbb{R} \to \mathbb{R}^n$ be as in (a), starting at $x$ and at $z$ respectively, with the same control $v$. Then
$$
\Vert y_x(t) - y_z(t) \Vert \le e^{C t}\, \Vert x - z \Vert \qquad \text{for all } t \ge 0.
$$

## Why it matters

These are the basic estimates on the dynamics of Tran's Section 2.1. Part (b) is the Grönwall estimate behind the continuity of the discounted value function ([[Discounted-Value-Regularity]]) and gives uniqueness of trajectories ([[Controlled-ODE-Existence-Uniqueness]]).

## Proof idea

For (a), $y(t) - y(s)$ is the integral of $b(y, v)$ between $s$ and $t$, whose norm is at most $C|t - s|$. For (b), the difference $w(t) = \Vert y_x(t) - y_z(t)\Vert$ satisfies $w(t) \le \Vert x - z \Vert + C \int_0^t w$, and Grönwall's inequality gives the bound.

## Fidelity

1. Tran (2021), Lemma 2.2, label `Lipschitz property of the trajectory`, `chapter2-HJ.tex`, lines 76–86; proof lines 91–106. Standing assumptions of Section 2.1 at lines 51–64.
2. Differences from the book:
   - The book states the lemma under all the assumptions of Section 2.1 ($V$ a compact metric space, $b$ continuous, bounded by $C$ and $C$-Lipschitz in $x$, with $C > 0$, and $v$ measurable). Part (a) is stated with the bound $\Vert b \Vert \le C$ alone and part (b) with the bound and the Lipschitz condition alone; no topology on $V$, continuity of $b$ or measurability of $v$ is needed. $C > 0$ is weakened to $C \ge 0$ in (b) and dropped in (a), where a negative $C$ forces $V$ to be empty or the statement to be vacuous.
   - The book's trajectories are the solutions of the ODE in integral form, with the integral taken for granted. The Lean asks, for each $t \ge 0$, that the integrand be integrable on $[0, t]$, so that the integral is a genuine one and not Lean's value $0$ for a non-integrable function; under the book's assumptions this holds for every continuous $y$ (`PDEBase.Control.intervalIntegrable_controlled_rhs`). Continuity of $y$ is not assumed: it follows from the integral identity.
   - The book states (b) for $t > 0$; the Lean states it for $t \ge 0$, where at $t = 0$ it reads $\Vert x - z \Vert \le \Vert x - z \Vert$.
   This is the full statement of Lemma 2.2, under weaker hypotheses.
3. Vacuity check: the hypotheses are satisfiable, for example $b = 0$, $C = 0$, and $y$, $y_x$, $y_z$ constant. The only integrals are interval integrals whose integrability is assumed. No division or infimum appears.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 2.2.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.ControlledODE`

**Lean:** `PDEBase.Control.controlledODE_lipschitz_time`, in `PDEBase.Control.ControlledODE`

```lean
PDEBase.Control.controlledODE_lipschitz_time.{u_1} {n : ℕ} {V : Type u_1}
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
  (hb_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z a‖ ≤ C) {v : ℝ → V}
  {x : EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
  (hy_int : ∀ (t : ℝ), 0 ≤ t → IntervalIntegrable (fun τ => b (y τ) (v τ)) MeasureTheory.volume 0 t)
  (hy_eq : ∀ (t : ℝ), 0 ≤ t → y t = x + ∫ (τ : ℝ) in 0..t, b (y τ) (v τ)) {t s : ℝ} (ht : 0 ≤ t)
  (hs : 0 ≤ s) : ‖y t - y s‖ ≤ C * |t - s|
```

**Proof record:** [[Controlled-ODE-Trajectory-Estimates.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
