---
type: "theorem"
title: "Lipschitz subsolutions of convex equations are the almost-everywhere subsolutions"
summary: "For H bounded and uniformly continuous on R^n x B(0, R) and convex in p, a Lipschitz function u is a viscosity subsolution of lambda u + H(x, Du) = 0 on R^n if and only if lambda u(x) + H(x, Du(x)) <= 0 for almost every x."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ConvexSubsolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $\lambda \in \mathbb{R}$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$;
3. $p \mapsto H(x, p)$ is convex for every $x$.

Let $u : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz. Then $u$ is a [[Static-Viscosity-Subsolution]] of $\lambda u + H(x, Du) = 0$ on $\mathbb{R}^n$ if and only if
$$
\lambda u(x) + H(x, \nabla u(x)) \le 0 \qquad \text{for Lebesgue-almost every } x \in \mathbb{R}^n.
$$
Here $\nabla u(x)$ is the gradient of $u$ at $x$; by Rademacher's theorem $u$ is differentiable almost everywhere, so the condition concerns genuine gradients (Lean's gradient is $0$ where $u$ is not differentiable, a null set).

## Why it matters

It is the theorem of Barron and Jensen that for convex Hamiltonians the viscosity and the almost-everywhere notions of subsolution agree for Lipschitz functions, which fails for nonconvex ones. It underlies the characterization of solutions by subgradients ([[Convex-Solution-Subdifferential-Characterization]]) and the equivalent definitions of the maximal subsolution ([[Maximal-Subsolution-With-Vertex]]).

## Proof idea

If $u$ is a viscosity subsolution, at every point of differentiability the gradient is in the Fréchet superdifferential, so the inequality holds there, hence almost everywhere by Rademacher's theorem. Conversely, mollify: $u_k = u * \rho_{r_k}$ is smooth, and by Jensen's inequality and convexity of $H(x, \cdot)$, $H(x, Du_k(x)) \le \int H(x, Du(y)) \rho_{r_k}(x - y)\, dy$, which is at most $H$ at the nearby points $y$ plus an error controlled by the uniform continuity of $H$ on $\mathbb{R}^n \times B(0, \mathrm{Lip}(u) + 1)$. So $u_k$ is a classical, hence viscosity, subsolution of $\lambda u_k + H(x, Du_k) \le \varepsilon_k$ with $\varepsilon_k \to 0$, and $u_k \to u$ uniformly; stability of subsolutions under uniform convergence concludes.

## Fidelity

1. Tran (2021), Theorem 2.32, label `Lec18 - thm1`, `chapter2-HJ.tex`, lines 1158–1166; proof lines 1168–1205. Standing assumption `con:H-coercive-convex` of Section 2.5 (lines 1070–1076).
2. Differences from the book:
   - The book assumes $\lambda \ge 0$ and $H$ coercive, $\inf_x H(x, p) \to \infty$ as $\Vert p \Vert \to \infty$, besides $\mathrm{BUC}$ on $\mathbb{R}^n \times B(0, R)$ and convexity. The Lean allows any real $\lambda$ and does not assume coercivity, which the proof does not use. This is the full statement, under weaker hypotheses.
   - The book's (ii), "an almost everywhere subsolution", is the displayed inequality almost everywhere, as here.
   - The viscosity subsolution is tested with the Fréchet superdifferential (Tran's Definition 1.9), and continuity of $u$ comes from the Lipschitz assumption.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert$, $\lambda = 0$, $u = 0$. Junk values: the gradient is Lean's $0$ off the set of differentiability points, which is null for a Lipschitz $u$, so the almost-everywhere condition is unaffected.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.32.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ConvexSubsolutions`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSubsolutions`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex {n : ℕ} {K : NNReal} {lam : ℝ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) (hu : LipschitzWith K u) :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u ↔
    ∀ᵐ (x : EuclideanSpace ℝ (Fin n)), lam * u x + H x (gradient u x) ≤ 0
```

**Proof record:** [[Convex-Subsolution-Ae-Characterization.proof]]

## Lean dependencies

- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
