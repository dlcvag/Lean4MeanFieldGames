---
type: "theorem"
title: "The values of a differential game are bounded and Lipschitz"
summary: "For 0 <= t <= T, |V(t, x)| and |U(t, x)| are at most C (T + 1), and with L = C (T + 1) exp(C T), both satisfy |W(t1, x1) - W(t2, x2)| <= C (1 + L) |t1 - t2| + L |x1 - x2| on [0, T] x R^n."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.abs_lowerGameValue_le", "PDEBase.Control.abs_upperGameValue_le", "PDEBase.Control.lowerGameValue_lipschitz", "PDEBase.Control.upperGameValue_lipschitz"]
challenge: "Challenges.PDEBase.Control.DifferentialGame"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be nonempty compact metric spaces with their Borel $\sigma$-algebras, let $T \in \mathbb{R}$, and let $f$, $h$ and $g$ satisfy the [[Differential-Game-Data|game assumptions]] with some constant $C$. Let $V$ and $U$ be the [[Differential-Game-Values|lower and upper values]] of the game on $[t, T]$. Then, for $W = V$ and for $W = U$:

1. $\lvert W(t, x) \rvert \le C (T + 1)$ for all $t \in [0, T]$ and $x \in \mathbb{R}^n$;
2. with $L = C (T + 1) e^{C T}$, for all $t_1, t_2 \in [0, T]$ and $x_1, x_2 \in \mathbb{R}^n$,
$$
\lvert W(t_1, x_1) - W(t_2, x_2) \rvert \le C (1 + L) \lvert t_1 - t_2 \rvert + L \lvert x_1 - x_2 \rvert .
$$

So $V$ and $U$ are bounded and Lipschitz on $[0, T] \times \mathbb{R}^n$, with constants depending only on $C$ and $T$.

## Why it matters

Boundedness and Lipschitz continuity put $V$ and $U$ in the class of bounded, uniformly continuous functions where the Isaacs equations have unique viscosity solutions ([[Game-Values-Solve-Isaacs-Equations]]).

## Proof idea

The bound holds for every payoff, $\lvert C_{x,t}(a, b) \rvert \le C (T - t) + C$. In space, as in the book: for a fixed strategy and control, trajectories from $x_1$ and $x_2$ stay within $e^{C (s - t)} \lvert x_1 - x_2 \rvert$ of each other by Gronwall's inequality, so the payoffs differ by at most $L \lvert x_1 - x_2 \rvert$, and so do the values. In time, which the book leaves as Exercise 36: by the dynamic programming principle ([[Differential-Game-DPP]]) between $t_1 < t_2$, $W(t_1, x)$ differs from values of $W(t_2, \cdot)$ at points within $C (t_2 - t_1)$ of $x$ by at most $C (t_2 - t_1)$, and the spatial bound finishes it.

## Fidelity

1. Tran (2021), Proposition 3.9, label `prop:bound upper lower values`, `chapter3-HJ.tex`, statement lines 357–374, proof lines 377–428; the time bound is Exercise 36, lines 514–516.
2. Differences from the book:
   - The book states $\lVert W \rVert_{L^\infty} + \lVert W_t \rVert_{L^\infty} + \lVert DW \rVert_{L^\infty} \le C(T)$ on $\mathbb{R}^n \times [0, T]$ and says before it (line 353) that $V$ and $U$ are bounded and Lipschitz. The statement here is the bounded and Lipschitz form, with explicit constants; for a function on $[0, T] \times \mathbb{R}^n$ a Lipschitz bound is equivalent to bounds on the almost-everywhere derivatives (Rademacher's theorem), which is how the book's norms of $W_t$ and $DW$ are to be read, as $W$ need not be differentiable.
   - The book proves only the bound and the spatial estimate, and leaves the time estimate as an exercise; both are proved here.
   - The book writes $W(x, t)$; here time comes first. Nonemptiness and the Borel $\sigma$-algebras of $A$ and $B$ are explicit here.
3. Vacuity check: satisfiable, for example by $A = B$ a point, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$. Junk values: none enter; the values are genuine by [[Differential-Game-Values]].
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Proposition 3.9.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DifferentialGame`

**Lean:** `PDEBase.Control.abs_lowerGameValue_le`, in `PDEBase.Control.DifferentialGame`

```lean
PDEBase.Control.abs_lowerGameValue_le.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] [MetricSpace B]
  [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
  (hdata : PDEBase.Control.IsGameData f h g C) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
  (x : EuclideanSpace ℝ (Fin n)) : |PDEBase.Control.lowerGameValue f h g T t x| ≤ C * (T + 1)
```

**Proof record:** [[Differential-Game-Values-Lipschitz.proof]]

## Lean dependencies

- [[Differential-Game-Data]]
- [[Differential-Game-Values]]
<!-- generated:end -->
