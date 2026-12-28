---
type: "theorem"
title: "Minima and infima of Lipschitz solutions of convex equations are solutions"
summary: "For a convex Hamiltonian, the minimum of two Lipschitz viscosity solutions of lambda u + H(x, Du) = 0 is a solution; and, for lambda >= 0 and H coercive, so is the infimum of any nonempty family of Lipschitz solutions that is finite at every point."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySolution_min_of_convex", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iInf_of_convex"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ConvexSolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $\lambda \in \mathbb{R}$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be convex in $p$ for every $x$.

1. Suppose that for every $R > 0$, $H$ is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$. If $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$ are Lipschitz and are [[Static-Viscosity-Solution|viscosity solutions]] of $\lambda u + H(x, Du) = 0$ on $\mathbb{R}^n$, then so is $\min \{ u_1, u_2 \}$.
2. Suppose that $\lambda \ge 0$ and $H$ is a [[Coercive-Static-Hamiltonian]]. Let $\{ f_i \}_{i \in I}$ be a family, indexed by a nonempty set $I$, of Lipschitz functions (each with its own constant) that are viscosity solutions of $\lambda u + H(x, Du) = 0$ on $\mathbb{R}^n$, and suppose that $\{ f_i(x) \}_{i \in I}$ is bounded below for every $x$. Then $u(x) = \inf_{i \in I} f_i(x)$ is a viscosity solution of $\lambda u + H(x, Du) = 0$ on $\mathbb{R}^n$.

## Why it matters

Infimum stability is special to convex equations; the corresponding statement for the Cauchy problem explains the Hopf–Lax formula as an infimum of simple solutions ([[Hopf-Lax-Compact-Initial-Data]]). It is used for the metric problems of Section 2.6.

## Proof idea

By [[Convex-Solution-Subdifferential-Characterization]], a Lipschitz solution is one at which $\lambda u + H(x, p) = 0$ for every subgradient $p$. A subgradient of $\min \{ u_1, u_2 \}$ at $x$ is a subgradient of whichever $u_i$ attains the minimum, which gives part 1, the subsolution test being the stability of subsolutions under minima for convex $H$. For part 2, coercivity and $\lambda \ge 0$ make all the solutions $f_i$ Lipschitz with a common constant, so the infimum is Lipschitz; it is a subsolution as the infimum of subsolutions with a common Lipschitz bound, and, after the reflection $v \mapsto -v$, a supersolution by the supremum lemma for subsolutions; Theorem 2.34 concludes.

## Fidelity

1. Tran (2021), Corollary 2.36, label `cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1339. Standing assumption `con:H-coercive-convex` (lines 1070–1076).
2. Differences from the book:
   - Part 1: the book assumes $\lambda \ge 0$ and $H$ coercive; the Lean allows any real $\lambda$ and does not assume coercivity.
   - Part 2: the book assumes that the infimum $u$ is finite and continuous. The Lean assumes it finite (pointwise bounded below) and proves continuity. It keeps the book's $\lambda \ge 0$ and coercivity, as part of [[Coercive-Static-Hamiltonian]], which also asks boundedness and uniform continuity on $\mathbb{R}^n \times B(0, R)$; the book's family is indexed by any set, which the Lean asks to be nonempty (for an empty family the infimum is $+\infty$ in the book, so not finite).
   This is the full statement, under weaker hypotheses.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert - 1$, $\lambda = 0$, $n \ge 1$, and the finitely many solutions $f_i(x) = -\Vert x - y_i \Vert$, $i = 1, \dots, k$. Junk values: the infimum is over a nonempty family bounded below at each point, so it is genuine.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 2.36.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ConvexSolutions`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySolution_min_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSolutions`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySolution_min_of_convex {n : ℕ} {K₁ K₂ : NNReal} {lam : ℝ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hu₁ : LipschitzWith K₁ u₁) (hu₂ : LipschitzWith K₂ u₂)
  (hsol₁ :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₁)
  (hsol₂ :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₂) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) fun x =>
    min (u₁ x) (u₂ x)
```

**Proof record:** [[Convex-Solution-Inf-Stability.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
