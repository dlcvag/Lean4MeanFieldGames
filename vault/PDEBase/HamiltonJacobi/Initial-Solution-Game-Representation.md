---
type: "theorem"
title: "A Lipschitz solution of an initial value problem is the lower value of a game"
summary: "If H is Lipschitz with |H(x, 0)| <= C, u0 is bounded and Lipschitz, and u is a bounded, uniformly continuous viscosity solution of u_t + H(x, Du) = 0 with u(0, .) = u0 that is R-Lipschitz in x, then u(t, x) is the lower value at time T - t of the game with f = C b, h = -H(x, a) - C a . b and terminal payoff u0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue"]
challenge: "Challenges.PDEBase.HamiltonJacobi.GameRepresentation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $C \ge 0$, $R \ge 0$ and $T > 0$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy $\lvert H(x, 0) \rvert \le C$ and $\lvert H(x, p) - H(y, q) \rvert \le C ( \lvert x - y \rvert + \lvert p - q \rvert )$ for all $x, y, p, q$. Let $u_0 : \mathbb{R}^n \to \mathbb{R}$ satisfy $\lvert u_0 \rvert \le C$ and $\lvert u_0(x) - u_0(y) \rvert \le C \lvert x - y \rvert$. Let $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be bounded and uniformly continuous on $[0, T] \times \mathbb{R}^n$, a [[Viscosity-Solution|viscosity solution]] of $u_t + H(x, D_x u) = 0$ in $(0, T) \times \mathbb{R}^n$, with $u(0, \cdot) = u_0$, and $R$-Lipschitz in $x$ at every time $t \in (0, T)$. Let $A = \bar B(0, R)$, $B = \bar B(0, 1)$, and consider the game with dynamics $f(x, a, b) = C b$, running payoff $h(x, a, b) = -H(x, a) - C\, a \cdot b$ and terminal payoff $u_0$. Then for every $t \in [0, T]$ and $x \in \mathbb{R}^n$, $u(t, x)$ is the [[Differential-Game-Values|lower value]] of that game at time $T - t$:
$$
u(t, x) = \inf_{\beta} \ \sup_{a} \Bigl( \int_{T - t}^T \bigl( -H(y(s), a(s)) - C\, a(s) \cdot \beta[a](s) \bigr)\, ds + u_0(y(T)) \Bigr),
$$
where $y' = C \beta[a]$ on $(T - t, T)$, $y(T - t) = x$, $\beta$ ranges over the [[Non-Anticipating-Strategy|non-anticipating strategies]] of player II on $[T - t, T]$ and $a$ over measurable controls into $A$.

## Why it matters

It is the representation of [[Terminal-Solution-Game-Representation]] for the Cauchy problem, which in Tran's book leads to the Hopf formula for $u_t + H(Du) = 0$ with convex initial data.

## Proof idea

As in the book: $v(t, x) = u(T - t, x)$ is a [[Terminal-Viscosity-Solution|terminal-value viscosity solution]] of $v_t + K(x, D_x v) = 0$ with $K = -H$ and $v(T, \cdot) = u_0$ (time reversal), $K$ satisfies the same hypotheses as $H$, and [[Terminal-Solution-Game-Representation]] applied to $v$ and $K$ gives $u(t, x) = v(T - t, x) = V(T - t, x)$.

## Fidelity

1. Tran (2021), Theorem 3.13, label `thm: rep u initial`, `chapter3-HJ.tex`, lines 632–650, and the remark after it at line 652; proof lines 654–672. Assumptions at lines 617–627.
2. Differences from the book: as for [[Terminal-Solution-Game-Representation]]. The book also assumes coercivity of $H$ and takes $u$ to be the unique viscosity solution, Lipschitz, with $R \ge \lVert Du \rVert_{L^\infty}$; here coercivity is not assumed, and $u$ with its Lipschitz bound in $x$ are hypotheses, which is more general. The book states the formula for $t \in (0, T)$; here for $t \in [0, T]$. The solution is in the library's sense for initial value problems ([[Viscosity-Solution]]), with the initial condition and the continuity as separate hypotheses.
3. Vacuity check: satisfiable, for example by $H = 0$, $u_0 = 0$, $u = 0$, $C = R = 0$, $T = 1$. Junk values: as in [[Terminal-Solution-Game-Representation]], none.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 3.13.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.GameRepresentation`

**Lean:** `PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue`, in `PDEBase.HamiltonJacobi.GameRepresentation`

```lean
PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
  (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH0 : ∀ (x : EuclideanSpace ℝ (Fin n)), |H x 0| ≤ C)
  (hHLip : ∀ (x y p q : EuclideanSpace ℝ (Fin n)), |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)), |u₀ x| ≤ C)
  (hu₀_lip : ∀ (x y : EuclideanSpace ℝ (Fin n)), |u₀ x - u₀ y| ≤ C * ‖x - y‖)
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = u₀ x)
  (hu_lip :
    ∀ t ∈ Set.Ioo 0 T, ∀ (x y : EuclideanSpace ℝ (Fin n)), |u (t, x) - u (t, y)| ≤ R * ‖x - y‖)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    ∀ (x : EuclideanSpace ℝ (Fin n)),
      u (t, x) =
        PDEBase.Control.lowerGameValue (fun x x_1 b => C • ↑b)
          (fun x a b => -H x ↑a - C * inner ℝ ↑a ↑b) u₀ T (T - t) x
```

**Proof record:** [[Initial-Solution-Game-Representation.proof]]

## Lean dependencies

- [[Differential-Game-Values]]
- [[Viscosity-Solution]]
<!-- generated:end -->
