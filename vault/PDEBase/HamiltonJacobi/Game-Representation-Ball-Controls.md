---
type: "theorem"
title: "Controls with values in a closed ball"
summary: "A map a from R to R^n is a measurable control with values in the closed ball of radius R exactly when it is measurable and |a(s)| <= R for every s."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.GameRepresentation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $R \in \mathbb{R}$, and let $a : \mathbb{R} \to \mathbb{R}^n$. Then there is a measurable map $\alpha : \mathbb{R} \to \bar B(0, R)$, for the Borel $\sigma$-algebra of the closed ball as a subspace of $\mathbb{R}^n$, with $\alpha(s) = a(s)$ for every $s$, if and only if $a$ is measurable and $\lvert a(s) \rvert \le R$ for every $s \in \mathbb{R}$.

## Why it matters

In the game of [[Terminal-Solution-Game-Representation]] and [[Initial-Solution-Game-Representation]], player I's controls take values in $A = \bar B(0, R)$. This identifies them with the measurable maps into $\mathbb{R}^n$ bounded by $R$, the description the book gives.

## Proof idea

The inclusion of the ball into $\mathbb{R}^n$ is measurable, so $a = \iota \circ \alpha$ is measurable and bounded by $R$. Conversely, a measurable map with values in the ball factors through the ball measurably, since the ball carries the subspace $\sigma$-algebra.

## Fidelity

1. Tran (2021), Remark 3.12, `chapter3-HJ.tex`, lines 601–603 (and line 652 for Theorem 3.13).
2. Differences from the book: the book says that a control of player I "means exactly" an element of $L^\infty([t, T], \mathbb{R}^n)$ with $\lVert a \rVert_{L^\infty} \le R$, that is, an almost-everywhere class of measurable maps on $[t, T]$ bounded by $R$ almost everywhere. The statement here is the pointwise version, for maps defined on $\mathbb{R}$ and bounded everywhere. It proves less than the book's sentence: the passage from "bounded almost everywhere" to "bounded everywhere" is a change of the control on a null set, which changes neither the trajectory nor the payoff (`PDEBase.Control.gameTrajectory_congr_ae`, `PDEBase.Control.gamePayoff_congr_ae`), but that step is not part of this statement.
3. Vacuity check: both sides hold for $a = 0$ when $R \ge 0$; for $R < 0$ both sides are false.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Remark 3.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.GameRepresentation`

**Lean:** `PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff`, in `PDEBase.HamiltonJacobi.GameRepresentation`

```lean
PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff {n : ℕ} {R : ℝ}
  {a : ℝ → EuclideanSpace ℝ (Fin n)} :
  (∃ α, Measurable α ∧ ∀ (s : ℝ), ↑(α s) = a s) ↔ Measurable a ∧ ∀ (s : ℝ), ‖a s‖ ≤ R
```

**Proof record:** [[Game-Representation-Ball-Controls.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
