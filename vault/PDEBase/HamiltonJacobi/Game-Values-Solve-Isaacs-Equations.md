---
type: "theorem"
title: "The lower and upper values of a differential game solve the Isaacs equations"
summary: "Under the standing assumptions of a differential game, the lower value V is the unique bounded, uniformly continuous viscosity solution of V_t + H^-(x, DV) = 0 in (0, T) x R^n with V(T, .) = g, and the upper value U is that of U_t + H^+(x, DU) = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution", "PDEBase.HamiltonJacobi.upperGameValue_isViscositySolution", "PDEBase.HamiltonJacobi.lowerGameValue_unique", "PDEBase.HamiltonJacobi.upperGameValue_unique"]
challenge: "Challenges.PDEBase.HamiltonJacobi.IsaacsEquation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be nonempty compact metric spaces with their Borel $\sigma$-algebras, let $T > 0$, and let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$, $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$ and $g : \mathbb{R}^n \to \mathbb{R}$ satisfy the [[Differential-Game-Data|game assumptions]] with some constant $C$. Let $V$ and $U$ be the [[Differential-Game-Values|lower and upper values]] of the game on $[0, T]$, and $H^-$ and $H^+$ its [[Isaacs-Hamiltonians|lower and upper Hamiltonians]]. Then:

1. $V$ is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^n$, $V(T, x) = g(x)$ for all $x$, and $V$ is a [[Terminal-Viscosity-Solution|terminal-value viscosity solution]] of the lower Isaacs equation
$$
V_t + H^-(x, D_x V) = 0 \qquad \text{in } (0, T) \times \mathbb{R}^n .
$$
Moreover, if $v : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^n$, is a terminal-value viscosity solution of the same equation in $(0, T) \times \mathbb{R}^n$, and $v(T, \cdot) = g$, then $v = V$ on $[0, T] \times \mathbb{R}^n$.
2. The same holds for $U$ and the upper Isaacs equation $U_t + H^+(x, D_x U) = 0$.

Here $H^\pm(x, D_x \varphi)$ is evaluated at the gradient vector of the test function, the vector that represents the linear map $D_x \varphi$.

## Why it matters

It identifies the values of a differential game with the solutions of Hamilton–Jacobi equations whose Hamiltonians need not be convex. Under the minimax condition the two values coincide ([[Game-Value-Under-Minimax-Condition]]), and conversely every Lipschitz solution of an equation with a Lipschitz Hamiltonian is the lower value of some game ([[Terminal-Solution-Game-Representation]]).

## Proof idea

As in the book, for $U$: if a test function $\varphi$ touches $U$ from above at $(t_0, x_0)$ and $\varphi_t + H^+(x_0, D\varphi) < -\theta < 0$, choose $b \in B$ attaining the minimum in $H^+$, so that for every control of player I the integrand $h + f \cdot D\varphi + \varphi_t$ stays below $-\theta/2$ along trajectories on a short interval $[t_0, t_0 + \sigma]$; with the chain rule along the trajectory, this contradicts the dynamic programming principle ([[Differential-Game-DPP]]). The supersolution half is symmetric, and needs a strategy for player I: by compactness of $B$ and continuity, finitely many points of $A$ suffice, chosen by a Borel map $B \to A$ with finitely many values, applied to player II's control. The result for $V$ follows by exchanging the players and negating the payoff, which turns $V$ into $-U$ of the new game and $H^-$ into $p \mapsto -H^{+}(x, -p)$ of the new game. Boundedness and uniform continuity come from [[Differential-Game-Values-Lipschitz]], the terminal value from the definition, and uniqueness from the comparison principle for terminal value problems, which applies because $H^\pm$ satisfy the bounds of [[Isaacs-Hamiltonians-Lipschitz]].

## Fidelity

1. Tran (2021), Theorem 3.4, label `thm:value functions games`, `chapter3-HJ.tex`, lines 184–203; the proof for $U$ at lines 433–506. Standing assumptions of Section 3.1 at lines 28–102.
2. Differences from the book:
   - The book says that $V$ and $U$ are "the viscosity solution" of the lower and upper Isaacs equations, with the terminal condition, in the sense of Definition 3.1, which includes $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ and the terminal inequalities. The statement here spells this out: the solution property, the terminal value, boundedness and uniform continuity, and uniqueness in that class. Uniqueness is what "the" asserts; the book proves it with its comparison principle (line 206 and Chapter 1).
   - The book proves the result for $U$ only; here both halves are proved, the one for $V$ by exchanging the players.
   - The book writes $V(x, t)$; here time comes first. The Hamiltonian is written as a function of the linear map $D_x \varphi$, converted to a vector by the inner product.
   - $A$ and $B$ are assumed nonempty and Borel; the book takes them compact metric spaces and leaves the rest implicit.
3. Vacuity check: the hypotheses are satisfiable (for example $A = B$ a point, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$, where $V = U = 0$). Junk values: in this setting every supremum and infimum in $V$, $U$ and $H^\pm$ is over a nonempty bounded set ([[Differential-Game-Values]], [[Isaacs-Hamiltonians]]), every payoff is a genuine integral, and the test functions are $C^1$, so their derivatives are genuine.
4. Misprints: the definition of solution uses the corrected reading of row 8 of `paper_registry/misprints/Tran2021.md`; see [[Terminal-Viscosity-Solution]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.IsaacsEquation`

**Lean:** `PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution`, in `PDEBase.HamiltonJacobi.IsaacsEquation`

```lean
PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution.{u_1, u_2} {n : ℕ} {A : Type u_1}
  {B : Type u_2} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
  (hdata : PDEBase.Control.IsGameData f h g C) (hT : 0 < T) :
  (PDEBase.HamiltonJacobi.IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p =>
        PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x_1
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      fun z => PDEBase.Control.lowerGameValue f h g T z.1 z.2) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)), PDEBase.Control.lowerGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
          ((fun z => PDEBase.Control.lowerGameValue f h g T z.1 z.2) '' Set.Icc 0 T ×ˢ Set.univ) ∧
        UniformContinuousOn (fun z => PDEBase.Control.lowerGameValue f h g T z.1 z.2)
          (Set.Icc 0 T ×ˢ Set.univ)
```

**Proof record:** [[Game-Values-Solve-Isaacs-Equations.proof]]

## Lean dependencies

- [[Differential-Game-Data]]
- [[Differential-Game-Values]]
- [[Isaacs-Hamiltonians]]
- [[Terminal-Viscosity-Solution]]
<!-- generated:end -->
