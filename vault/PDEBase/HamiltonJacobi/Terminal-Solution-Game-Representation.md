---
type: "theorem"
title: "A Lipschitz solution of a terminal value problem is the lower value of a game"
summary: "If H is Lipschitz with |H(x, 0)| <= C, g is bounded and Lipschitz, and u is a bounded, uniformly continuous viscosity solution of u_t + H(x, Du) = 0 with u(T, .) = g that is R-Lipschitz in x, then u is the lower value of the game with A the ball of radius R, B the unit ball, f = C b and h = H(x, a) - C a . b."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue"]
challenge: "Challenges.PDEBase.HamiltonJacobi.GameRepresentation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $C \ge 0$, $R \ge 0$ and $T > 0$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy, for all $x, y, p, q$,
$$
\lvert H(x, 0) \rvert \le C, \qquad \lvert H(x, p) - H(y, q) \rvert \le C \bigl( \lvert x - y \rvert + \lvert p - q \rvert \bigr).
$$
Let $g : \mathbb{R}^n \to \mathbb{R}$ satisfy $\lvert g \rvert \le C$ and $\lvert g(x) - g(y) \rvert \le C \lvert x - y \rvert$. Let $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be bounded and uniformly continuous on $[0, T] \times \mathbb{R}^n$, a [[Terminal-Viscosity-Solution|terminal-value viscosity solution]] of $u_t + H(x, D_x u) = 0$ in $(0, T) \times \mathbb{R}^n$, with $u(T, \cdot) = g$, and $R$-Lipschitz in $x$ at every time $t \in (0, T)$:
$$
\lvert u(t, x) - u(t, y) \rvert \le R \lvert x - y \rvert .
$$
Let $A = \bar B(0, R)$ and $B = \bar B(0, 1)$, closed balls of $\mathbb{R}^n$, and consider the game with dynamics $f(x, a, b) = C b$, running payoff $h(x, a, b) = H(x, a) - C\, a \cdot b$ and terminal payoff $g$. Then for every $t \in [0, T]$ and $x \in \mathbb{R}^n$,
$$
u(t, x) = V(t, x) = \inf_{\beta} \ \sup_{a} \Bigl( \int_t^T \bigl( H(y(s), a(s)) - C\, a(s) \cdot \beta[a](s) \bigr)\, ds + g(y(T)) \Bigr),
$$
the [[Differential-Game-Values|lower value]] of that game, where $y' = C \beta[a]$ on $(t, T)$, $y(t) = x$, $\beta$ ranges over the [[Non-Anticipating-Strategy|non-anticipating strategies]] of player II on $[t, T]$ and $a$ over measurable controls with values in $A$.

## Why it matters

It represents the solution of a Hamilton–Jacobi equation with a Lipschitz Hamiltonian that need not be convex as the value of a game, as the Hopf–Lax and control formulas do for convex Hamiltonians. The initial value version is [[Initial-Solution-Game-Representation]].

## Proof idea

By [[Lipschitz-Hamiltonian-Max-Min]], the lower Hamiltonian of this game equals $H(x, p)$ for $\lvert p \rvert \le R$ ([[Isaacs-Hamiltonians]]). The book concludes at once from [[Game-Values-Solve-Isaacs-Equations]], but the two Hamiltonians differ for $\lvert p \rvert > R$, so a step is needed: a test function touching an $R$-Lipschitz function of $x$ at a point has spatial gradient of norm at most $R$ there, so $u$ also solves $u_t + H^-(x, D_x u) = 0$. The game data satisfy the [[Differential-Game-Data|game assumptions]] with constant $C (1 + 2R)$, and the uniqueness in [[Game-Values-Solve-Isaacs-Equations]] identifies $u$ with the lower value.

## Fidelity

1. Tran (2021), Theorem 3.11, label `thm: rep u terminal`, `chapter3-HJ.tex`, lines 572–589; proof lines 591–599. Assumptions (3.20) at lines 532–539 and (3.21) at lines 541–543.
2. Differences from the book:
   - The book also assumes coercivity, $\lim_{\lvert p \rvert \to \infty} \inf_x H(x, p) = +\infty$, and takes $u$ to be the unique viscosity solution, which is Lipschitz by Chapter 1, with $R$ a bound for $\lVert Du \rVert_{L^\infty}$. Here coercivity is not assumed, and $u$ with its Lipschitz bound $R$ in $x$ are hypotheses: the book's $u$ satisfies them (it is bounded, Lipschitz, a solution, with $\lvert u(t, x) - u(t, y) \rvert \le R \lvert x - y \rvert$), so the book's theorem is the case where coercivity supplies $u$. This is more general than the book.
   - The book assumes $\lVert g \rVert_{L^\infty} + \lVert Dg \rVert_{L^\infty} \le C$, which implies the bounds on $g$ here.
   - The book states the formula for $t \in (0, T)$; here also for $t = 0$ and $t = T$.
   - The book's proof applies Theorem 3.4 (i) as if the lower Hamiltonian of the game were $H$; the step above fills that gap. It is a gap in the proof, not an error in the statement.
   - The controls: player I's measurable controls into $\bar B(0, R)$, Borel for the subspace topology; see [[Game-Representation-Ball-Controls]] for the book's description of them.
3. Vacuity check: satisfiable, for example by $H = 0$, $g = 0$, $u = 0$, $C = R = 0$, $T = 1$. Junk values: the lower value is genuine because the game satisfies the [[Differential-Game-Data|game assumptions]] with compact, nonempty $A$ and $B$ ([[Differential-Game-Values]]).
4. Misprints: the notion of solution uses the corrected reading of row 8 of `paper_registry/misprints/Tran2021.md` ([[Terminal-Viscosity-Solution]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.GameRepresentation`

**Lean:** `PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue`, in `PDEBase.HamiltonJacobi.GameRepresentation`

```lean
PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
  (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH0 : ∀ (x : EuclideanSpace ℝ (Fin n)), |H x 0| ≤ C)
  (hHLip : ∀ (x y p q : EuclideanSpace ℝ (Fin n)), |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)), |g x| ≤ C)
  (hg_lip : ∀ (x y : EuclideanSpace ℝ (Fin n)), |g x - g y| ≤ C * ‖x - y‖)
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol :
    PDEBase.HamiltonJacobi.IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
  (hu_term : ∀ (x : EuclideanSpace ℝ (Fin n)), u (T, x) = g x)
  (hu_lip :
    ∀ t ∈ Set.Ioo 0 T, ∀ (x y : EuclideanSpace ℝ (Fin n)), |u (t, x) - u (t, y)| ≤ R * ‖x - y‖)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    ∀ (x : EuclideanSpace ℝ (Fin n)),
      u (t, x) =
        PDEBase.Control.lowerGameValue (fun x x_1 b => C • ↑b)
          (fun x a b => H x ↑a - C * inner ℝ ↑a ↑b) g T t x
```

**Proof record:** [[Terminal-Solution-Game-Representation.proof]]

## Lean dependencies

- [[Differential-Game-Values]]
- [[Terminal-Viscosity-Solution]]
<!-- generated:end -->
