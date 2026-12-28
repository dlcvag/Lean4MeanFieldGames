---
type: "theorem"
title: "Under the minimax condition the lower and upper values coincide"
summary: "If the lower and upper Hamiltonians of a differential game agree, then U = V on [0, T] x R^n, and this common value is a viscosity solution of u_t + H(x, Du) = 0 with u(T, .) = g, where H = H^- = H^+."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax"]
challenge: "Challenges.PDEBase.HamiltonJacobi.IsaacsEquation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be nonempty compact metric spaces with their Borel $\sigma$-algebras, let $T > 0$, and let $f$, $h$ and $g$ satisfy the [[Differential-Game-Data|game assumptions]] with some constant $C$. Assume the [[Isaacs-Minimax-Condition]] $H^- = H^+$, and write $H$ for this common function ([[Isaacs-Hamiltonians]]). Then the [[Differential-Game-Values|lower and upper values]] agree,
$$
U(t, x) = V(t, x) \qquad \text{for all } (t, x) \in [0, T] \times \mathbb{R}^n,
$$
and $U$ is a [[Terminal-Viscosity-Solution|terminal-value viscosity solution]] of $u_t + H(x, D_x u) = 0$ in $(0, T) \times \mathbb{R}^n$. By [[Game-Values-Solve-Isaacs-Equations]], which this theorem does not restate, $U$ is moreover bounded and uniformly continuous on $[0, T] \times \mathbb{R}^n$ with $U(T, \cdot) = g$, and is the only such solution.

## Why it matters

When the minimax condition holds the game has a value, the common value of $U$ and $V$, characterized as the solution of a single Hamilton–Jacobi equation; [[Isaacs-Example-Abs-Difference]] gives an equation with a nonconvex Hamiltonian of this kind.

## Proof idea

$V$ and $U$ are both bounded, uniformly continuous solutions of the same terminal value problem, since $H^- = H^+$ ([[Game-Values-Solve-Isaacs-Equations]]), and that problem has only one such solution.

## Fidelity

1. Tran (2021), Corollary 3.6, `chapter3-HJ.tex`, lines 218–230.
2. Differences from the book: the Lean conclusion is the equality $U = V$ on $[0, T] \times \mathbb{R}^n$ and the solution property of $U$ for the Hamiltonian written as $H^-$, which equals $H$ by assumption; the boundedness, uniform continuity, terminal value and uniqueness quoted in the Statement are those of [[Game-Values-Solve-Isaacs-Equations]], not repeated in this theorem's Lean conclusion. The standing assumptions are as there.
3. Vacuity check: satisfiable by the game of [[Isaacs-Example-Abs-Difference]] (with $C = \sqrt{2}$ and, for instance, $g = 0$) or by a game with $B$ a point.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 3.6.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.IsaacsEquation`

**Lean:** `PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax`, in `PDEBase.HamiltonJacobi.IsaacsEquation`

```lean
PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax.{u_1, u_2} {n : ℕ} {A : Type u_1}
  {B : Type u_2} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
  (hdata : PDEBase.Control.IsGameData f h g C) (hT : 0 < T)
  (hminimax : PDEBase.HamiltonJacobi.IsaacsMinimaxCondition f h) :
  (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ,
      PDEBase.Control.upperGameValue f h g T p.1 p.2 =
        PDEBase.Control.lowerGameValue f h g T p.1 p.2) ∧
    PDEBase.HamiltonJacobi.IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p =>
        PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x_1
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      fun z => PDEBase.Control.upperGameValue f h g T z.1 z.2
```

**Proof record:** [[Game-Value-Under-Minimax-Condition.proof]]

## Lean dependencies

- [[Differential-Game-Data]]
- [[Differential-Game-Values]]
- [[Isaacs-Hamiltonians]]
- [[Isaacs-Minimax-Condition]]
- [[Terminal-Viscosity-Solution]]
<!-- generated:end -->
