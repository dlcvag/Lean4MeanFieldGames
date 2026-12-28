---
type: "theorem"
title: "The Hamiltonians of a differential game are Lipschitz and ordered"
summary: "For compact nonempty control spaces and dynamics and running payoff that are continuous, bounded by C and C-Lipschitz in x, the lower and upper Hamiltonians are C-Lipschitz in p, satisfy |H(x, p) - H(y, p)| <= C (1 + |p|) |x - y|, and H^- <= H^+."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isaacsHamiltonians_lipschitz_and_le"]
challenge: "Challenges.PDEBase.HamiltonJacobi.IsaacsHamiltonians"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $A$ and $B$ be nonempty compact topological spaces, and let $C \ge 0$. Let $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$ and $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$ be continuous, with $\lvert f(x, a, b) \rvert \le C$, $\lvert h(x, a, b) \rvert \le C$, $\lvert f(x, a, b) - f(y, a, b) \rvert \le C \lvert x - y \rvert$ and $\lvert h(x, a, b) - h(y, a, b) \rvert \le C \lvert x - y \rvert$ for all $x, y, a, b$. Let $H^-$ and $H^+$ be the [[Isaacs-Hamiltonians|lower and upper Hamiltonians]] of the game. Then, for $H = H^-$ and for $H = H^+$, and all $x, y, p, q \in \mathbb{R}^n$,
$$
\lvert H(x, p) - H(x, q) \rvert \le C \lvert p - q \rvert, \qquad
\lvert H(x, p) - H(y, p) \rvert \le C (1 + \lvert p \rvert) \lvert x - y \rvert,
$$
and $H^-(x, p) \le H^+(x, p)$ for all $x, p$.

## Why it matters

The two Lipschitz bounds are the structure conditions under which the comparison principle holds for $u_t + H(x, Du) = 0$, so each Isaacs equation has at most one bounded, uniformly continuous viscosity solution with given terminal data ([[Game-Values-Solve-Isaacs-Equations]]). The order $H^- \le H^+$ gives, through that comparison, $V \le U$ for the lower and upper values.

## Proof idea

For fixed $(a, b)$ the function $f(x, a, b) \cdot p + h(x, a, b)$ is $C$-Lipschitz in $p$ and changes by at most $C \lvert x - y \rvert \lvert p \rvert + C \lvert x - y \rvert$ in $x$; suprema and infima over compact sets of functions with a common bound on their differences keep that bound. For the order, $\inf_b (\cdot)(a, b) \le \inf_b \sup_{a'} (\cdot)(a', b) = H^+$ for each $a$, and then take the supremum over $a$, as in the book.

## Fidelity

1. Tran (2021), Lemma 3.3, `chapter3-HJ.tex`, lines 153–166; proof lines 168–181. Standing assumptions of Section 3.1 at lines 29 and 49–70.
2. Differences from the book:
   - The book asserts the bounds with some constant $C$; here the constant is the explicit $C$ of the hypotheses, which is a stronger statement.
   - The book's $A$ and $B$ are compact metric spaces; here compact topological spaces suffice. Nonemptiness, which the book takes for granted, is assumed. The terminal payoff $g$ plays no part and is not assumed.
   - By the compactness and continuity hypotheses, every supremum and infimum in $H^\pm$ is attained ([[Isaacs-Hamiltonians]]), so no junk value enters.
3. Vacuity check: the hypotheses hold for $A = B$ a point, $f = 0$, $h = 0$, $C = 0$, and for the game of [[Isaacs-Example-Abs-Difference]] with $C = \sqrt{2}$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 3.3.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.IsaacsHamiltonians`

**Lean:** `PDEBase.HamiltonJacobi.isaacsHamiltonians_lipschitz_and_le`, in `PDEBase.HamiltonJacobi.IsaacsHamiltonians`

```lean
PDEBase.HamiltonJacobi.isaacsHamiltonians_lipschitz_and_le.{u_1, u_2} {n : ℕ} {A : Type u_1}
  {B : Type u_2} [TopologicalSpace A] [CompactSpace A] [Nonempty A] [TopologicalSpace B]
  [CompactSpace B] [Nonempty B] {C : ℝ} (hC : 0 ≤ C)
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} (hf_cont : Continuous fun q => f q.1 q.2.1 q.2.2)
  (hf_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (a : A) (b : B), ‖f x a b‖ ≤ C)
  (hf_lip : ∀ (x y : EuclideanSpace ℝ (Fin n)) (a : A) (b : B), ‖f x a b - f y a b‖ ≤ C * ‖x - y‖)
  (hh_cont : Continuous fun q => h q.1 q.2.1 q.2.2)
  (_hh_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (a : A) (b : B), |h x a b| ≤ C)
  (hh_lip : ∀ (x y : EuclideanSpace ℝ (Fin n)) (a : A) (b : B), |h x a b - h y a b| ≤ C * ‖x - y‖) :
  (∀ (x p q : EuclideanSpace ℝ (Fin n)),
      |PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x p -
            PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x q| ≤
        C * ‖p - q‖) ∧
    (∀ (x y p : EuclideanSpace ℝ (Fin n)),
        |PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x p -
              PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h y p| ≤
          C * (1 + ‖p‖) * ‖x - y‖) ∧
      (∀ (x p q : EuclideanSpace ℝ (Fin n)),
          |PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h x p -
                PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h x q| ≤
            C * ‖p - q‖) ∧
        (∀ (x y p : EuclideanSpace ℝ (Fin n)),
            |PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h x p -
                  PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h y p| ≤
              C * (1 + ‖p‖) * ‖x - y‖) ∧
          ∀ (x p : EuclideanSpace ℝ (Fin n)),
            PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h x p ≤
              PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h x p
```

**Proof record:** [[Isaacs-Hamiltonians-Lipschitz.proof]]

## Lean dependencies

- [[Isaacs-Hamiltonians]]
<!-- generated:end -->
