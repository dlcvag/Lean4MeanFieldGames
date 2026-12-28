---
type: "theorem"
title: "The Hamiltonian |p1| - |p2| as the Hamiltonian of a game with a value"
summary: "For n = 2, A = B = [-1, 1], f(x, a, b) = (a, b) and h = 0, both the lower and the upper Hamiltonian equal |p1| - |p2|, so the game satisfies the minimax condition."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example3_7_lowerIsaacsHamiltonian", "PDEBase.HamiltonJacobi.example3_7_upperIsaacsHamiltonian", "PDEBase.HamiltonJacobi.example3_7_minimaxCondition"]
challenge: "Challenges.PDEBase.HamiltonJacobi.IsaacsExample"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $A = B = [-1, 1]$, and consider the game in $\mathbb{R}^2$ with dynamics $f(x, a, b) = (a, b)$ and running payoff $h = 0$. Its [[Isaacs-Hamiltonians|lower and upper Hamiltonians]] are
$$
H^-(x, p) = H^+(x, p) = \lvert p_1 \rvert - \lvert p_2 \rvert \qquad \text{for all } x, p = (p_1, p_2) \in \mathbb{R}^2,
$$
so the game satisfies the [[Isaacs-Minimax-Condition]].

## Why it matters

It shows that a Hamiltonian that is neither convex nor concave in $p$ arises from a game with a value, so the solution of $u_t + \lvert u_{x_1} \rvert - \lvert u_{x_2} \rvert = 0$ with terminal data is the common value of that game ([[Game-Value-Under-Minimax-Condition]]).

## Proof idea

$(a, b) \cdot p = a p_1 + b p_2$ separates: the minimum over $b \in [-1, 1]$ of $b p_2$ is $-\lvert p_2 \rvert$ whatever $a$ is, and the maximum over $a$ of $a p_1$ is $\lvert p_1 \rvert$ whatever $b$ is, so both orders give $\lvert p_1 \rvert - \lvert p_2 \rvert$.

## Fidelity

1. Tran (2021), Example 3.7, `chapter3-HJ.tex`, lines 233–245.
2. Differences from the book: none in substance. The book's coordinates $p_1, p_2$ are the coordinates $0$ and $1$ of the Lean vector, and $A = B = [-1, 1]$ is the subtype of $\mathbb{R}$. The Hamiltonians are suprema and infima, which are attained here, as the book's max and min.
3. Vacuity check: no hypotheses.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 3.7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.IsaacsExample`

**Lean:** `PDEBase.HamiltonJacobi.example3_7_lowerIsaacsHamiltonian`, in `PDEBase.HamiltonJacobi.TerminalViscosity`

```lean
PDEBase.HamiltonJacobi.example3_7_lowerIsaacsHamiltonian (x p : EuclideanSpace ℝ (Fin 2)) :
  PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian (fun x a b => !₂[↑a, ↑b]) (fun x x_1 x_2 => 0) x p =
    |p.ofLp 0| - |p.ofLp 1|
```

**Proof record:** [[Isaacs-Example-Abs-Difference.proof]]

## Lean dependencies

- [[Isaacs-Hamiltonians]]
- [[Isaacs-Minimax-Condition]]
<!-- generated:end -->
