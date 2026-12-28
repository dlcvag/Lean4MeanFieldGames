---
type: "definition"
title: "Minimax condition for a differential game"
summary: "A two-player zero-sum differential game satisfies the minimax (Isaacs) condition if its lower and upper Hamiltonians agree at every (x, p)."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsaacsMinimaxCondition"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be sets, and let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$ and $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$. The game with dynamics $f$ and running payoff $h$ satisfies the **minimax condition** if its [[Isaacs-Hamiltonians|lower and upper Hamiltonians]] are equal:
$$
H^-(x, p) = H^+(x, p) \qquad \text{for all } x, p \in \mathbb{R}^n.
$$

## Why it matters

Under the minimax condition the lower and upper values of the game coincide and solve one Hamilton–Jacobi equation ([[Game-Value-Under-Minimax-Condition]]); the book says that the game then has a value.

## Behaviour

It holds for $A = B = [-1, 1]$, $f(x, a, b) = (a, b)$ and $h = 0$ ([[Isaacs-Example-Abs-Difference]]). It fails for $A = B = \{-1, 1\}$, $n = 1$, $f = 0$ and $h(x, a, b) = ab$, where $H^- = -1$ and $H^+ = 1$ (see [[Isaacs-Hamiltonians]]).

## Fidelity

1. Tran (2021), Definition 3.5, label `game-value`, `chapter3-HJ.tex`, lines 207–213.
2. Differences from the book: the book calls the condition "the game has a value" and writes it with max and min; the definition uses the suprema and infima of [[Isaacs-Hamiltonians]], which are the book's maxima and minima under the book's hypotheses (compact nonempty $A$ and $B$, continuous $f$ and $h$), the setting of every theorem that uses it. The quantifier over all $(x, p) \in \mathbb{R}^n \times \mathbb{R}^n$ is the book's.
3. Vacuity check: satisfiable, by the first example under Behaviour, and not always true, by the second.
4. The definition was moved unchanged from `PDEBase.HamiltonJacobi.TerminalViscosity` to `PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Definition 3.5.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsaacsMinimaxCondition`, in `PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians`

```lean
PDEBase.HamiltonJacobi.IsaacsMinimaxCondition.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2}
  (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
