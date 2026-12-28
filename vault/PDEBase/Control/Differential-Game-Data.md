---
type: "definition"
title: "Standing assumptions on the data of a differential game"
summary: "The dynamics f and running payoff h are continuous on R^n x A x B, bounded by C and C-Lipschitz in x uniformly in the controls, and the terminal payoff g is bounded by C and C-Lipschitz, for one constant C >= 0."
tags: ["pde", "control", "differential-games"]
aliases: []
lean: ["PDEBase.Control.IsGameData", "PDEBase.Control.IsGameData.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be topological spaces, let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$, $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$ and $g : \mathbb{R}^n \to \mathbb{R}$, and let $C \in \mathbb{R}$. The triple $(f, h, g)$ satisfies the **game assumptions with constant $C$** if $C \ge 0$ and, for all $x, x_1, x_2 \in \mathbb{R}^n$, $a \in A$ and $b \in B$:

- $f$ and $h$ are continuous on $\mathbb{R}^n \times (A \times B)$;
- $\lvert f(x, a, b) \rvert \le C$ and $\lvert h(x, a, b) \rvert \le C$;
- $\lvert f(x_1, a, b) - f(x_2, a, b) \rvert \le C \lvert x_1 - x_2 \rvert$ and $\lvert h(x_1, a, b) - h(x_2, a, b) \rvert \le C \lvert x_1 - x_2 \rvert$;
- $\lvert g(x) \rvert \le C$ and $\lvert g(x_1) - g(x_2) \rvert \le C \lvert x_1 - x_2 \rvert$.

## Why it matters

These are the standing assumptions of Tran's Section 3.1, under which game trajectories exist and are unique ([[Differential-Game-Trajectory-Payoff]]) and the lower and upper values ([[Differential-Game-Values]]) satisfy the dynamic programming principle ([[Differential-Game-DPP]]), are bounded and Lipschitz ([[Differential-Game-Values-Lipschitz]]), and solve the Isaacs equations ([[Game-Values-Solve-Isaacs-Equations]]).

## Behaviour

For example $n = 1$, $A = B = [-1, 1]$, $f(x, a, b) = a + b$ (bounded by $2$), $h(x, a, b) = \sin x$ and $g(x) = \cos x$ satisfy the assumptions with $C = 2$. Unbounded data such as $g(x) = x$ do not satisfy them for any $C$.

## Fidelity

1. Tran (2021), Section 3.1, `chapter3-HJ.tex`, lines 49–56 (the dynamics $f$) and 63–77 (the payoffs $h$ and $g$).
2. Differences from the book:
   - The book takes a constant $C > 0$ for $f$ and, separately, a constant for $h$ and $g$, each "there exists $C$". Here one constant $C \ge 0$ serves for all; given the book's constants, their maximum serves here, and conversely, so the assumptions are the same.
   - The book asks for continuity of $h$ and $f$ on $\mathbb{R}^n \times A \times B$, as here. It does not ask $g$ to be continuous separately, since it is Lipschitz; neither does the definition.
   - The book's $A$ and $B$ are compact metric spaces. The structure only needs topologies, to state continuity; every theorem that uses it adds that $A$ and $B$ are nonempty compact metric spaces with their Borel $\sigma$-algebras.
3. Vacuity check: satisfiable, by the example under Behaviour, or by $f = 0$, $h = 0$, $g = 0$, $C = 0$.
4. The definition was moved unchanged from `PDEBase.Control.DifferentialGame` to `PDEBase.Spec.Control.DifferentialGame` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these lines.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsGameData`, in `PDEBase.Spec.Control.DifferentialGame`

```lean
PDEBase.Control.IsGameData.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2} [TopologicalSpace A]
  [TopologicalSpace B] (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
