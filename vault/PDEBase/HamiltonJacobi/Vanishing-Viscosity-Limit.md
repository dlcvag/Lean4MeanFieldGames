---
type: "theorem"
title: "Vanishing viscosity limits are viscosity solutions"
summary: "Locally uniform limits of solutions of the viscous equation with viscosity tending to zero are viscosity solutions of the first-order equation, and under uniform Lipschitz bounds a convergent subsequence exists."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity", "PDEBase.HamiltonJacobi.exists_vanishing_viscosity_limit"]
challenge: "Challenges.PDEBase.HamiltonJacobi.VanishingViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $H : (\mathbb{R}^d)^* \to \mathbb{R}$ be continuous, and let $\varepsilon_k > 0$ with $\varepsilon_k \to 0$. Write $\Delta_x$ for the Laplacian in the space variable. Say that $u_k$ solves the viscous equation classically on $(0, \infty) \times \mathbb{R}^d$ if for every $t > 0$ and $x \in \mathbb{R}^d$: $s \mapsto u_k(s, x)$ is differentiable at $t$, $y \mapsto u_k(t, y)$ is $C^2$ near $x$, and
$$
\partial_t u_k(t, x) + H\bigl(D_x u_k(t, x)\bigr) = \varepsilon_k\, \Delta_x u_k(t, x).
$$

1. Suppose each $u_k : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is continuous on $(0, \infty) \times \mathbb{R}^d$ and solves the viscous equation classically there, and $u_k \to u$ locally uniformly on $(0, \infty) \times \mathbb{R}^d$. Then $u$ is a [[Viscosity-Solution]] of $\partial_t u + H(D_x u) = 0$ on $(0, \infty) \times \mathbb{R}^d$.
2. Suppose in addition that $u_0 : \mathbb{R}^d \to \mathbb{R}$ and $C \ge 0$ are given, each $u_k$ is continuous on the closed set $[0, \infty) \times \mathbb{R}^d$ and solves the viscous equation classically on $(0, \infty) \times \mathbb{R}^d$, $u_k(0, x) = u_0(x)$ for all $x$, and
$$
\lvert \partial_t u_k(t, x) \rvert + \|D_x u_k(t, x)\| \le C \qquad \text{for all } k,\ t > 0,\ x \in \mathbb{R}^d.
$$
Then there exist a strictly increasing $\sigma : \mathbb{N} \to \mathbb{N}$ and a function $u$, continuous on $[0, \infty) \times \mathbb{R}^d$, such that $u_{\sigma(j)} \to u$ locally uniformly on $[0, \infty) \times \mathbb{R}^d$, $u(0, x) = u_0(x)$ for every $x$, and $u$ is a viscosity solution of $\partial_t u + H(D_x u) = 0$ on $(0, \infty) \times \mathbb{R}^d$.

## Why it matters

This is the vanishing viscosity method for existence of viscosity solutions: it produces a Lipschitz viscosity solution of the Cauchy problem from smooth solutions of the regularised equation, and shows that the notion of viscosity solution is consistent with the limit of viscous approximations.

## Proof idea

For (1), take a $C^1$ test function; by [[Viscosity-Smooth-Test-Equivalence]] it suffices to test with smooth functions. Make the extremum strict by adding a quadratic, apply [[Strict-Extrema-Stability-Space-Time]] to get local maxima of $u_{\sigma(m)} - \psi$ at points converging to the touching point, and use at these points the vanishing of the first derivatives of $u_k - \psi$ and the non-positivity of the Laplacian of $u_k - \psi$. Substituting in the viscous equation gives $\psi_t + H(D_x \psi) \le \varepsilon\, \Delta_x \psi$ at those points, and letting $m \to \infty$ gives the subsolution inequality; the supersolution inequality is the mirror image. For (2), the derivative bound makes $\{u_k\}$ equi-Lipschitz on $[0, \infty) \times \mathbb{R}^d$, with the common value $u_0$ at $t = 0$; Arzelà–Ascoli on an exhaustion by compact cylinders and a diagonal extraction give $\sigma$ and $u$, the initial condition passes to the limit, and (1) applies.

## Fidelity

1. Tran (2021), Theorem 1.13 (existence of viscosity solutions via the vanishing viscosity method), `chapter1-HJ.tex`, lines 659–675, proof lines 677–700.
2. Differences from the book:
   - The book's data: the initial datum $u_0$ is bounded, uniformly continuous and Lipschitz; for each $\varepsilon > 0$ the viscous problem has a unique smooth solution; and the bound $|u^\varepsilon_t| + |Du^\varepsilon| \le C$ holds for $\varepsilon \in (0, 1)$ with $C$ independent of $\varepsilon$, on $\mathbb{R}^n \times [0, \infty)$. The Lean takes a sequence of solutions with $\varepsilon_k \to 0$ as a hypothesis (no uniqueness, no existence for each $\varepsilon$), requires only $C^2$ regularity in $x$ and differentiability in $t$ rather than smoothness, requires the bound for every $k$ with $C \ge 0$ (the book has $C > 0$), asks for it on $t > 0$ only, and imposes nothing on $u_0$. These are all weaker hypotheses than the book's. The Lipschitz and boundedness of $u_0$ are not needed: pointwise boundedness of $u_k$ at each point follows from $u_k(0, \cdot) = u_0$ together with the derivative bound.
   - The book uses a family $\{\varepsilon_j\} \searrow 0$ of subsequence indices; the Lean uses a sequence $\varepsilon_k \to 0$ (not necessarily monotone) and a strictly increasing $\sigma$.
   - Conclusion: the book says the limit is a viscosity solution of the Cauchy problem, with $u \in C(\mathbb{R}^n \times [0, \infty))$; the Lean spells it out as continuity on $[0, \infty) \times \mathbb{R}^d$, locally uniform convergence there, the initial condition, and the viscosity solution property on the open half-space.
   - Part (1) is the book's second paragraph (the proof of the subsolution property) stated as a stand-alone theorem without the derivative bound, for both sub- and supersolutions; the book proves only the subsolution case. Part (2) is the full theorem.
   - The $t$-derivative is the one-variable derivative of $s \mapsto u_k(s, x)$ and the equation is required at every point of $(0, \infty) \times \mathbb{R}^d$, as in the book.
3. Vacuity check: the hypotheses are satisfiable, for example $H(p) = 0$, $u_k(t, x) = c$ constant, any $\varepsilon_k$. In the statement, `deriv` in $t$ and `fderiv` and the Laplacian in $x$ are all taken at points where the hypotheses give differentiability (differentiable in $t$ at each $t > 0$, $C^2$ in $x$ near each point), so none is a junk value; the norm of the derivative is the operator norm of a continuous linear functional, equal to the Euclidean norm of the gradient. No integral, infimum, supremum or division occurs. The derivative bound holds on $t > 0$ and the hypothesis of continuity at $t = 0$ is separate, which is needed to pass the initial condition to the limit.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.13 or Lemma 1.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingViscosity`

**Lean:** `PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity`, in `PDEBase.HamiltonJacobi.VanishingViscosity`

```lean
PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity {d : ℕ}
  {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H) {ε : ℕ → ℝ}
  (hε_pos : ∀ (k : ℕ), 0 < ε k) (hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0))
  {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (huk_cont : ∀ (k : ℕ), ContinuousOn (uk k) (Set.Ioi 0 ×ˢ Set.univ))
  (huk_diff_t :
    ∀ (k : ℕ),
      ∀ t ∈ Set.Ioi 0,
        ∀ (x : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ (fun s => uk k (s, x)) t)
  (huk_c2_x :
    ∀ (k : ℕ),
      ∀ t ∈ Set.Ioi 0, ∀ (x : EuclideanSpace ℝ (Fin d)), ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
  (huk_pde :
    ∀ (k : ℕ),
      ∀ t ∈ Set.Ioi 0,
        ∀ (x : EuclideanSpace ℝ (Fin d)),
          deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
            ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
  (hu_tend : TendstoLocallyUniformlyOn uk u Filter.atTop (Set.Ioi 0 ×ˢ Set.univ)) :
  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0) (fun x x_1 p => H p) u
```

**Proof record:** [[Vanishing-Viscosity-Limit.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
