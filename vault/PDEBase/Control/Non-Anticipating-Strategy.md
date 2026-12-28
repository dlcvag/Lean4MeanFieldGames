---
type: "definition"
title: "Non-anticipating strategy"
summary: "A strategy on [t, T] maps measurable controls of one player to measurable controls of the other, so that controls agreeing almost everywhere on [t, s) are sent to controls agreeing almost everywhere on [t, s), for every s in [t, T]."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.IsNonAnticipating"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $A$ and $B$ be sets with $\sigma$-algebras and let $t, T \in \mathbb{R}$. A map $\alpha$ from controls $b : \mathbb{R} \to B$ to controls $\alpha[b] : \mathbb{R} \to A$ is a **non-anticipating strategy on $[t, T]$** if

1. $\alpha[b]$ is measurable whenever $b$ is measurable, and
2. for all measurable $b_1, b_2$ and every $s \in [t, T]$: if $b_1 = b_2$ almost everywhere on $[t, s)$, then $\alpha[b_1] = \alpha[b_2]$ almost everywhere on $[t, s)$.

The same definition, with the roles of $A$ and $B$ exchanged, gives the strategies $\beta$ of player II, from controls $a$ to controls $\beta[a]$.

## Why it matters

The lower value of the game lets player II answer player I's control through a non-anticipating strategy, and the upper value lets player I do so ([[Differential-Game-Values]]). Non-anticipation means a player reacts only to what the other has already played.

## Behaviour

Constant maps are non-anticipating (`PDEBase.Control.isNonAnticipating_const`), and so is a strategy that applies a fixed measurable map $\sigma : B \to A$ pointwise, $\alpha[b](s) = \sigma(b(s))$. A strategy that looks ahead, such as $\alpha[b](s) = \sigma(b(s + 1))$, is not in general. Gluing a strategy on $[t, s_0]$ with one on $[s_0, T]$ at time $s_0$ gives a strategy on $[t, T]$ (`PDEBase.Control.isNonAnticipating_splice`).

## Fidelity

1. Tran (2021), Section 3.1, `chapter3-HJ.tex`, lines 85–96: the sets $\Sigma_t$ and $\Gamma_t$ of strategies of players I and II, and the definition of non-anticipating at lines 89–92.
2. Differences from the book:
   - The book's strategies are maps $\mathcal{B}_t \to \mathcal{A}_t$ between the sets of measurable controls on $[t, T]$, with controls that agree almost everywhere identified (line 36), and asks that $b_1 = b_2$ on $[t, s)$ implies $\alpha[b_1] = \alpha[b_2]$ on $[t, s)$. Here strategies act on controls defined on $\mathbb{R}$, are constrained only on measurable ones, and the equalities are almost everywhere, which is what the book's identification gives. The condition at $s = T$ makes the strategy respect almost-everywhere equality on $[t, T)$, so it is well defined on the book's classes. Every book strategy gives one here, by restricting and extending controls, and conversely; the values built from them are the same, since the trajectory and payoff depend only on the controls on $[t, T]$ up to null sets ([[Differential-Game-Trajectory-Payoff]]).
3. Vacuity check: satisfiable, by the constant strategies cited above (which need $A$ nonempty).
4. The definition was moved unchanged from `PDEBase.Control.DifferentialGame` to `PDEBase.Spec.Control.DifferentialGame` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these lines.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsNonAnticipating`, in `PDEBase.Spec.Control.DifferentialGame`

```lean
PDEBase.Control.IsNonAnticipating.{u_1, u_2} {A : Type u_1} {B : Type u_2} [MeasurableSpace A]
  [MeasurableSpace B] (t T : ℝ) (α : (ℝ → B) → ℝ → A) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
