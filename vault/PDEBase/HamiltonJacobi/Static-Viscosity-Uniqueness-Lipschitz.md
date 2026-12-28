---
type: "theorem"
title: "Uniqueness for the static Hamilton–Jacobi equation with one Lipschitz solution"
summary: "If the Hamiltonian is uniformly continuous on slabs, two bounded continuous viscosity solutions of u + H(x, Du) = 0 on the whole space, one of them Lipschitz, are equal."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_unique_of_lipschitz"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$ (open ball, product metric). Let $L \ge 0$. Let $u : \mathbb{R}^n \to \mathbb{R}$ be bounded, globally $L$-Lipschitz, and a [[Static-Viscosity-Solution]] of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Let $v : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, and also a [[Static-Viscosity-Solution]] of the same equation on $\mathbb{R}^n$. Then $u = v$ as functions on $\mathbb{R}^n$. The function carrying the Lipschitz bound is $u$; $v$ is only continuous.

## Why it matters

It identifies the Lipschitz solution produced by Perron's method ([[Perron-Static-Viscosity-Solution]]) with every bounded continuous solution, for a Hamiltonian that need not be Lipschitz in $x$ or $p$. This is the uniqueness assertion the book draws after the existence theorem, bypassing the vanishing viscosity method.

## Proof idea

Both inequalities come from [[Static-Viscosity-Comparison-Lipschitz]]. Since $u$ is a Lipschitz subsolution and $v$ a continuous supersolution, the second comparison gives $u \le v$. Since $v$ is a continuous subsolution and $u$ a Lipschitz supersolution, the first comparison (with the roles of the functions exchanged) gives $v \le u$. The two inequalities give equality.

## Fidelity

1. Tran (2021), Remark 1.21, item 3 (`rem:2-comment`), `chapter1-HJ.tex`, lines 999–1017, and the paragraph after Theorem 1.30 (lines 1581–1583) that states uniqueness under coercivity by that remark. The uniqueness statement itself is not displayed as a numbered result: the book says that with a Lipschitz solution available uniqueness of $\mathrm{BUC}$ solutions follows from the argument of Theorem 1.18.
2. Differences from the book:
   - The book takes $v \in \mathrm{BUC}(\mathbb{R}^n)$; the Lean takes $v$ bounded and continuous only, which is more general.
   - The Lean assumes the Lipschitz solution $u$ is bounded as well; the book's solution is assumed to be Lipschitz and in $\mathrm{BUC}$ implicitly. A Lipschitz function is uniformly continuous, so the only extra content is boundedness.
   - The assumption on $H$ is uniform continuity on slabs, without boundedness, a weakening of the book's $\mathrm{BUC}(\mathbb{R}^n \times B(0, R))$; see [[Static-Viscosity-Comparison-Lipschitz]].
   - The Lean states the result as a corollary of the comparison, as the book does, and has no separate book statement.
3. Vacuity check: satisfiable for $H = 0$ on $\mathbb{R}^n$ (uniformly continuous on slabs): the equation is $u = 0$ and $u = v = 0$ are bounded, Lipschitz and solutions, with $D^\pm 0 = \{0\}$ and $0 + 0 = 0$. The statement contains no derivative with a junk value (the differentials are inequality-defined sets), no integral, infimum, supremum or division.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern item 3 of Remark 1.21.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_unique_of_lipschitz`, in `PDEBase.HamiltonJacobi.StaticComparisonLipschitz`

```lean
PDEBase.HamiltonJacobi.staticViscosity_unique_of_lipschitz {n : ℕ} {L : NNReal}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_lip : LipschitzWith L u) (hv_bdd : Bornology.IsBounded (Set.range v)) (hv_cont : Continuous v)
  (hu_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
  (hv_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
  u = v
```

**Proof record:** [[Static-Viscosity-Uniqueness-Lipschitz.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->
