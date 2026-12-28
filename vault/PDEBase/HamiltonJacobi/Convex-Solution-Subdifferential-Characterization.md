---
type: "theorem"
title: "Lipschitz solutions of convex equations are characterized by their subdifferentials"
summary: "For H bounded and uniformly continuous on R^n x B(0, R) and convex in p, a Lipschitz function u is a viscosity solution of lambda u + H(x, Du) = 0 on R^n if and only if lambda u(x) + H(x, p) = 0 for every x and every p in the Frechet subdifferential of u at x."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ConvexSolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $\lambda \in \mathbb{R}$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$;
3. $p \mapsto H(x, p)$ is convex for every $x$.

Let $u : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz. Then $u$ is a [[Static-Viscosity-Solution]] of $\lambda u + H(x, Du) = 0$ on $\mathbb{R}^n$ if and only if
$$
\lambda u(x) + H(x, p) = 0 \qquad \text{for every } x \in \mathbb{R}^n \text{ and every } p \in D^- u(x),
$$
where $D^- u(x)$ is the [[Frechet-Subdifferential]] of $u$ at $x$.

## Why it matters

For convex equations the supersolution test only needs to be checked where it can be checked, at subgradients, and there it becomes an equality; no test on the superdifferential is needed. This gives the stability of solutions under infima ([[Convex-Solution-Inf-Stability]]).

## Proof idea

If $u$ is a solution, the supersolution test gives $\ge 0$ at every subgradient; for $\le 0$, a Lipschitz $u$ that is a subsolution is an almost-everywhere subsolution ([[Convex-Subsolution-Ae-Characterization]]), and for a subgradient $p$ at $x$ one perturbs $u$ by a cone so that $p$ is approximated by gradients at nearby differentiability points, then uses convexity and continuity of $H$. Conversely, the equality at subgradients gives the supersolution test, and the almost-everywhere inequality at differentiability points (where the gradient is a subgradient) gives the subsolution test, again by [[Convex-Subsolution-Ae-Characterization]].

## Fidelity

1. Tran (2021), Theorem 2.34, label `Lec18 - thm2`, `chapter2-HJ.tex`, lines 1220–1231; proof lines 1236–1272. Standing assumption `con:H-coercive-convex` (lines 1070–1076).
2. Differences from the book: the book assumes $\lambda \ge 0$ and $H$ coercive; the Lean allows any real $\lambda$ and does not assume coercivity. This is the full statement, under weaker hypotheses. The viscosity solution is tested with Fréchet differentials (Tran's Definition 1.9), and continuity of $u$ comes from the Lipschitz assumption.
3. Not in the requested list: this note covers Theorem 2.34, which the list of Chapter 2 items for this task omitted, though its Lean was on `main` without a note; Corollary 2.36 depends on it.
4. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert - 1$, $\lambda = 0$, $u(x) = -\Vert x \Vert$, which is a solution in every dimension $n \ge 1$. The Fréchet subdifferential is defined by an inequality and is empty where $u$ has no subgradient; no derivative with a junk value appears.
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.34.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ConvexSolutions`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSolutions`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex {n : ℕ}
  {K : NNReal} {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) (hu : LipschitzWith K u) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u ↔
    ∀ (x p : EuclideanSpace ℝ (Fin n)),
      p ∈ AnalysisBase.Convex.frechetSubdiff u x → lam * u x + H x p = 0
```

**Proof record:** [[Convex-Solution-Subdifferential-Characterization.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
