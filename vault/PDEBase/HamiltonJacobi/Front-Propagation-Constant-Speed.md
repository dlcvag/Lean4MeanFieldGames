---
type: "theorem"
title: "Front propagation at constant speed: the solution is a minimum over a ball"
summary: "For alpha > 0 and bounded uniformly continuous u_0, u(x, t) = min of u_0 over the closed ball of radius alpha t about x is a bounded uniformly continuous viscosity solution of u_t + alpha |Du| = 0 with u(., 0) = u_0, and it is the only one."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution", "PDEBase.HamiltonJacobi.frontPropagation_ball_unique"]
challenge: "Challenges.PDEBase.HamiltonJacobi.FrontPropagation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \ge 0$ be an integer, let $\alpha > 0$, and let $u_0 : \mathbb{R}^d \to \mathbb{R}$ be bounded and uniformly continuous. For $t \ge 0$ and $x \in \mathbb{R}^d$ let
$$
u(t, x) = \inf \{ u_0(y) \,:\, \Vert y - x \Vert \le \alpha t \},
$$
the infimum of a nonempty set of real numbers bounded below. (In Lean, $u$ is defined by the same formula for every real $t$; for $t < 0$ the set is empty and the value is Lean's $0$, which no item uses.) Then:

1. for every $t \ge 0$ and $x$, the infimum is attained: $u(t, x) = u_0(y)$ for some $y$ with $\Vert y - x \Vert \le \alpha t$;
2. $u(0, x) = u_0(x)$ for every $x$;
3. $u$ is bounded and uniformly continuous on $[0, \infty) \times \mathbb{R}^d$;
4. $u$ is a [[Viscosity-Solution]] of $u_t + \alpha \Vert D_x u \Vert = 0$ in $(0, \infty) \times \mathbb{R}^d$;
5. (uniqueness) if $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is a viscosity solution of $v_t + \alpha \Vert D_x v \Vert = 0$ in $(0, \infty) \times \mathbb{R}^d$ with $v(0, \cdot) = u_0$, and $v$ is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ for every $T > 0$, then $v(t, x) = \min \{ u_0(y) \,:\, \Vert y - x \Vert \le \alpha t \}$ for all $t \ge 0$ and $x$.

## Why it matters

It is the simplest explicit representation formula for a first-order front propagation problem: the sublevel sets $\{ u(t, \cdot) \le c \}$ grow at speed $\alpha$, being the sets within distance $\alpha t$ of $\{ u_0 \le c \}$, and the superlevel sets shrink, and the solution at $(t, x)$ sees only the data in the ball of radius $\alpha t$, the domain of dependence of [[Finite-Speed-Of-Propagation]].

## Proof idea

The minimum is attained on the compact ball by continuity of $u_0$. Uniform continuity in $x$ comes from the modulus of $u_0$; in $t$, from radial projection between balls of different radii. The family satisfies the semigroup property $u(t + s, x) = \min \{ u(t, y) \,:\, \Vert y - x \Vert \le \alpha s \}$, from which the subsolution and supersolution tests follow directly for $C^1$ test functions, as for the Hopf–Lax formula with $L$ the indicator of the ball of radius $\alpha$. Uniqueness is the comparison principle for $u_t + H(Du) = 0$ with the Lipschitz Hamiltonian $\alpha \Vert p \Vert$ ([[Viscosity-Uniqueness-Cauchy]]).

## Fidelity

1. Tran (2021), Corollary 2.29, label `coro:Front`, `chapter2-HJ.tex`, lines 1036–1042, for the problem `C-Front` (lines 980–988) with $a \equiv \alpha$.
2. Differences from the book:
   - The book deduces the corollary from Theorem 2.28, the representation for a general speed $a(x)$, whose proof is left as an exercise; the Lean proves the corollary directly. Theorem 2.28 is not formalized.
   - The book's "unique viscosity solution" is a solution in $\mathrm{BUC}(\mathbb{R}^d \times [0, T))$ for every $T$ (Definition 1.5). Items 1 to 4 show that the formula is such a solution, and item 5 that any solution bounded and uniformly continuous on each $[0, T] \times \mathbb{R}^d$ with the same initial datum equals it. Continuity is kept outside the viscosity predicate and stated in items 3 and 5. This is the full statement of the corollary.
   - The book writes $u(x, t)$ and the Lean $u(t, x)$; the spatial gradient is a linear functional, whose norm is the Euclidean norm of the gradient vector.
3. Vacuity check: the hypotheses are satisfiable, for example $u_0 = 0$, $\alpha = 1$. The infimum is over a nonempty compact image for $t \ge 0$ (item 1), hence genuine; for $t < 0$ the ball is empty and the value is Lean's convention, which no item uses.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 2.29.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.FrontPropagation`

**Lean:** `PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution`, in `PDEBase.HamiltonJacobi.FrontPropagation`

```lean
PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution {d : ℕ} {α : ℝ} (hα : 0 < α)
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin d)), |u₀ x| ≤ M)
  (hu₀_uc : UniformContinuous u₀) :
  have u := fun q => sInf (u₀ '' Metric.closedBall q.2 (α * q.1));
  (∀ t ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), ∃ y ∈ Metric.closedBall x (α * t), u (t, x) = u₀ y) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) = u₀ x) ∧
      Bornology.IsBounded (u '' Set.Ici 0 ×ˢ Set.univ) ∧
        UniformContinuousOn u (Set.Ici 0 ×ˢ Set.univ) ∧
          PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0) (fun x x_1 p => α * ‖p‖) u
```

**Proof record:** [[Front-Propagation-Constant-Speed.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
