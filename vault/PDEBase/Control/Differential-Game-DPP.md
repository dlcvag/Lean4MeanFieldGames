---
type: "theorem"
title: "Dynamic programming principle for the values of a differential game"
summary: "For 0 <= t < t + sigma <= T, V(t, x) is the infimum over strategies beta of player II of the supremum over controls a of the payoff on [t, t + sigma] plus V(t + sigma, y(t + sigma)); the same holds for U with the roles of the players exchanged."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.lowerGameValue_dpp", "PDEBase.Control.upperGameValue_dpp"]
challenge: "Challenges.PDEBase.Control.DifferentialGame"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be nonempty compact metric spaces with their Borel $\sigma$-algebras, let $T \in \mathbb{R}$, and let $f$, $h$ and $g$ satisfy the [[Differential-Game-Data|game assumptions]] with some constant $C$. Let $V$ and $U$ be the [[Differential-Game-Values|lower and upper values]] of the game on $[t, T]$, and for controls $a$, $b$ let $y = y_{x, t, a, b}$ be the [[Differential-Game-Trajectory-Payoff|game trajectory]] from $x$ at time $t$. Then for all $t, \sigma$ with $0 \le t < t + \sigma \le T$ and every $x \in \mathbb{R}^n$,
$$
V(t, x) = \inf_{\beta} \ \sup_{a} \Bigl\{ \int_t^{t + \sigma} h\bigl(y(s), a(s), \beta[a](s)\bigr)\, ds + V\bigl(t + \sigma, y(t + \sigma)\bigr) \Bigr\}, \quad y = y_{x, t, a, \beta[a]},
$$
$$
U(t, x) = \sup_{\alpha} \ \inf_{b} \Bigl\{ \int_t^{t + \sigma} h\bigl(y(s), \alpha[b](s), b(s)\bigr)\, ds + U\bigl(t + \sigma, y(t + \sigma)\bigr) \Bigr\}, \quad y = y_{x, t, \alpha[b], b},
$$
where $\beta$ and $\alpha$ range over the [[Non-Anticipating-Strategy|non-anticipating strategies]] on $[t, T]$ of players II and I, and $a$ and $b$ over measurable controls. Each inner set is nonempty and bounded, since the integral is at most $C \sigma$ and $\lvert V \rvert, \lvert U \rvert \le C (T + 1)$ in absolute value ([[Differential-Game-Values-Lipschitz]]), and each outer set is nonempty, so all suprema and infima are genuine.

## Why it matters

The dynamic programming principle is the tool from which the Isaacs equations for $V$ and $U$ are derived ([[Game-Values-Solve-Isaacs-Equations]]), and from which the Lipschitz continuity of the values in time follows ([[Differential-Game-Values-Lipschitz]]).

## Proof idea

For $V$, as in the book. Write $W$ for the right side. Given $\varepsilon > 0$, glue a nearly optimal strategy for $W$ on $[t, t + \sigma)$ with, for each point $z$ reached at time $t + \sigma$, a nearly optimal strategy for $V(t + \sigma, z)$; the glued map is a non-anticipating strategy, since the point reached depends only on the controls before $t + \sigma$, and it gives $V \le W + 2\varepsilon$. Conversely, fix a nearly optimal strategy for $V$, a nearly worst control $a_1$ on $[t, t + \sigma)$, and restrict the strategy to controls that follow $a_1$ before $t + \sigma$; this gives a strategy from $t + \sigma$ and $W \le V + 3\varepsilon$. The principle for $U$ follows by exchanging the players and negating the payoff.

## Fidelity

1. Tran (2021), Theorem 3.8, `chapter3-HJ.tex`, statement lines 252–260, proof lines 263–351 (for $V$; the book says the proof for $U$ is similar).
2. Differences from the book:
   - The book writes $y_x$ for the trajectory on $[t, t + \sigma]$; here it is the trajectory on $[t, T]$ evaluated on $[t, t + \sigma]$, which is the same curve by uniqueness.
   - The book writes $V(x, t)$; here time comes first. The sets of strategies and controls are those of [[Non-Anticipating-Strategy]] and [[Differential-Game-Trajectory-Payoff]], which give the book's values.
   - The book takes $A$ and $B$ compact metric spaces; nonemptiness and the Borel $\sigma$-algebras are made explicit here. $T$ is any real, but the hypothesis $0 \le t < t + \sigma \le T$ forces $T > 0$, as in the book.
3. Vacuity check: satisfiable, for example by $A = B$ a point, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$, $t = 0$, $\sigma = 1$. Junk values: none enter, as explained at the end of the Statement; the integrand $s \mapsto h(y(s), a(s), \beta[a](s))$ is measurable and bounded, hence integrable on $[t, t + \sigma]$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 3.8.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DifferentialGame`

**Lean:** `PDEBase.Control.lowerGameValue_dpp`, in `PDEBase.Control.DifferentialGameDPP`

```lean
PDEBase.Control.lowerGameValue_dpp.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2} [MetricSpace A]
  [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] [MetricSpace B] [CompactSpace B]
  [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
  (hdata : PDEBase.Control.IsGameData f h g C) {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ)
  (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
  PDEBase.Control.lowerGameValue f h g T t x =
    sInf
      {r |
        ∃ β,
          PDEBase.Control.IsNonAnticipating t T β ∧
            r =
              sSup
                {c |
                  ∃ a,
                    Measurable a ∧
                      c =
                        (∫ (s : ℝ) in t..t + σ,
                            h (PDEBase.Control.gameTrajectory f t T x a (β a) s) (a s) (β a s)) +
                          PDEBase.Control.lowerGameValue f h g T (t + σ)
                            (PDEBase.Control.gameTrajectory f t T x a (β a) (t + σ))}}
```

**Proof record:** [[Differential-Game-DPP.proof]]

## Lean dependencies

- [[Differential-Game-Data]]
- [[Differential-Game-Trajectory-Payoff]]
- [[Differential-Game-Values]]
- [[Non-Anticipating-Strategy]]
<!-- generated:end -->
