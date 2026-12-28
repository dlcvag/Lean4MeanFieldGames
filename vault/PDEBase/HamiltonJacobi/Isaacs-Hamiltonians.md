---
type: "definition"
title: "Lower and upper Hamiltonians of a differential game"
summary: "For dynamics f(x, a, b) and running payoff h(x, a, b), the lower Hamiltonian is H^-(x, p) = sup over a of inf over b of f(x, a, b) . p + h(x, a, b), and the upper Hamiltonian H^+(x, p) takes the infimum over b of the supremum over a."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian", "PDEBase.HamiltonJacobi.upperIsaacsHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be sets, and let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$ and $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$. For $x, p \in \mathbb{R}^n$, the **lower Hamiltonian** and the **upper Hamiltonian** of the game with dynamics $f$ and running payoff $h$ are
$$
H^-(x, p) = \sup_{a \in A} \inf_{b \in B} \bigl( f(x, a, b) \cdot p + h(x, a, b) \bigr), \qquad
H^+(x, p) = \inf_{b \in B} \sup_{a \in A} \bigl( f(x, a, b) \cdot p + h(x, a, b) \bigr),
$$
suprema and infima of sets of real numbers, with Lean's value $0$ for a supremum of a set that is empty or not bounded above, and for an infimum of a set that is empty or not bounded below.

When $A$ and $B$ are nonempty compact topological spaces and $f$ and $h$ are continuous on $\mathbb{R}^n \times A \times B$, every supremum and infimum here is of a nonempty bounded set and is attained, so $H^-$ and $H^+$ are the book's max–min and min–max; every theorem that uses them assumes this.

## Why it matters

These are the Hamiltonians of the Isaacs equations: the lower value of the game solves $V_t + H^-(x, DV) = 0$ and the upper value solves $U_t + H^+(x, DU) = 0$ ([[Game-Values-Solve-Isaacs-Equations]]). They are Lipschitz and satisfy $H^- \le H^+$ ([[Isaacs-Hamiltonians-Lipschitz]]), and the game has a value when they agree ([[Isaacs-Minimax-Condition]]).

## Behaviour

For a single player ($B$ a point) both reduce to $\sup_a (f(x, a) \cdot p + h(x, a))$. When these suprema are finite for every $p$, as when $A$ is compact and $f$ and $h$ are continuous in $a$, this is a convex function of $p$, as a supremum of affine functions. Without that, the real-valued convention of the Statement can break convexity: for $n = 1$, $A = [0, \infty)$, $f(x, a) = a$ and $h = 1$, the supremum is $1$ for $p \le 0$ and is set to $0$ for $p > 0$, where it is infinite, so its values $1, 1, 0$ at $p = -1, 0, 1$ are not convex. With two players they need not be convex or concave. In [[Isaacs-Example-Abs-Difference]], $A = B = [-1, 1]$, $f(x, a, b) = (a, b)$ and $h = 0$ give $H^- = H^+ = \lvert p_1 \rvert - \lvert p_2 \rvert$, which is neither. With $A = B = \{-1, 1\}$, $n = 1$, $f(x, a, b) = 0$ and $h(x, a, b) = ab$, one has $H^- = -1 < 1 = H^+$: the order of the two players' choices matters.

## Fidelity

1. Tran (2021), Section 3.1, `chapter3-HJ.tex`, lines 145–151.
2. Differences from the book:
   - The book writes $\max_{a \in A} \min_{b \in B}$ and $\min_{b \in B} \max_{a \in A}$, with $A$ and $B$ compact metric spaces and $f$ and $h$ continuous (lines 29 and 49–70). The definition takes suprema and infima over arbitrary sets; with the book's hypotheses (and $A$, $B$ nonempty, which the book takes for granted) they are attained, as stated above (`PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian_attained`, `PDEBase.HamiltonJacobi.upperIsaacsHamiltonian_attained`). Without them the definition can take Lean's junk value $0$, which no theorem relies on.
   - $p$ is a vector of $\mathbb{R}^n$ and $f(x, a, b) \cdot p$ its inner product with $f(x, a, b)$, as in the book.
3. Vacuity check: none needed for a definition of a real-valued function; the example under Behaviour shows the two can differ.
4. The definitions were moved unchanged from `PDEBase.HamiltonJacobi.IsaacsHamiltonians` to `PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these lines.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians`

```lean
PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian.{u_1, u_2} {n : ℕ} {A : Type u_1} {B : Type u_2}
  (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ) (x p : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
