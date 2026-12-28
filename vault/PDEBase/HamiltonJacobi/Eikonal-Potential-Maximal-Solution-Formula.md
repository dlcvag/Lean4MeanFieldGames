---
type: "theorem"
title: "Action formula for the maximal solution of $\\lvert Du\\rvert = V(x)$ pointed at $0$"
summary: "For V bounded, uniformly continuous and nonnegative, the maximal solution of |Du| = V in ℝⁿ \\ {0}, u(0) = 0, is the infimum of ∫₀ᵗ (|γ'|²/4 + V(γ)²) ds over t > 0 and absolutely continuous paths from 0 to x. The book prints V(γ) where its proof gives V(γ)²."
tags: ["pde", "hamilton-jacobi", "eikonal", "maximal-subsolution", "optimal-control"]
aliases: ["Corollary 2.48 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-COR-2-48-EIKONAL-FORMULA"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $V : \mathbb{R}^n \to \mathbb{R}$ be bounded, uniformly continuous and nonnegative. Let $m_0$ be the [[Maximal-Subsolution-With-Vertex]] of $H(x, p) = \lvert p\rvert - V(x)$ at level $0$, which is the maximal viscosity solution of
$$
\lvert Du\rvert = V(x) \ \text{ in } \mathbb{R}^n \setminus \{0\}, \qquad u(0) = 0.
$$
Then for every $x \in \mathbb{R}^n$, $m_0(x)$ is the greatest lower bound of the [[Path-Action-Set]] of $L(y, v) = \tfrac14\lvert v\rvert^2 + V(y)^2$, level $0$, $\{0\}$ and $x$:
$$
m_0(x) = \inf \Bigl\{ \int_0^t \Bigl( \frac{\lvert\gamma'(s)\rvert^2}{4} + V(\gamma(s))^2 \Bigr)\,ds \,:\, t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) = 0,\ \gamma(t) = x \Bigr\}.
$$

## Why it matters

It is the first application of [[Maximal-Subsolution-Action-Formula]] to a Hamiltonian that is not superlinear: the eikonal equation with a potential, whose maximal solution pointed at $0$ is the distance from $0$ in the metric $V(x)\lvert dx\rvert$. [[Norm-Minus-Potential-Maximal-Subsolution]] decides when this function is a solution at $0$ too.

## Proof idea

As in the book: since $V \ge 0$, $\lvert p\rvert \le V(x)$ if and only if $\lvert p\rvert^2 \le V(x)^2$, so $H$ and $\tilde H(x, p) = \lvert p\rvert^2 - V(x)^2$ have the same subsolutions at level $0$ and the same maximal subsolution. $\tilde H$ satisfies the hypotheses of Theorem 2.47, with Legendre transform $\tfrac14\lvert v\rvert^2 + V(x)^2$, and $0$ is an admissible level ([[Norm-Minus-Potential-Maximal-Subsolution]]), so Theorem 2.47 applies with $\mu = 0$.

## Fidelity

1. Tran (2021), Corollary 2.48, `chapter2-HJ.tex`, lines 1812–1826; proof lines 1828–1839.
2. Differences from the book:
   - **$V(\gamma(s))^2$ in the integrand, where the book prints $V(\gamma(s))$.** The square is needed: for $V \equiv c > 0$ the maximal solution is $c\lvert x\rvert$ ([[Norm-Hamiltonian-Maximal-Subsolution]] scaled), while the printed infimum is $\inf_{t > 0}(\lvert x\rvert^2/(4t) + ct) = \sqrt{c}\,\lvert x\rvert$. The book's proof uses the Lagrangian $\tfrac14\lvert v\rvert^2 + V(x)^2$, which gives the formula stated here. This is finding `TRAN-COR-2-48-SQUARE` in `paper_registry/Tran2021.toml` and row 7 of `paper_registry/misprints/Tran2021.md`.
   - The maximal solution is the library's [[Maximal-Subsolution-With-Vertex]] of $\lvert p\rvert - V(x)$ at level $0$, which is the maximal viscosity solution of the pointed problem by Theorem 2.39 and Corollary 2.41 ([[Maximal-Subsolution-Lipschitz]], [[Maximal-Subsolution-Global-Characterization]]); the statement is the formula for that function.
   - The equality is stated as a greatest lower bound, and paths with non-integrable action are left out ([[Path-Action-Set]]).
3. Vacuity check: the hypotheses hold for $V \equiv c \ge 0$, where both sides are $c\lvert x\rvert$; the set is nonempty for every $x$.
4. Misprints: row 7 of `paper_registry/misprints/Tran2021.md` (the square), read as $V^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet {n : ℕ}
  {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_bdd : ∃ C, ∀ (x : EuclideanSpace ℝ (Fin n)), |V x| ≤ C)
  (hV_uc : UniformContinuous V) (hV_nonneg : ∀ (x : EuclideanSpace ℝ (Fin n)), 0 ≤ V x)
  (x : EuclideanSpace ℝ (Fin n)) :
  IsGLB (PDEBase.HamiltonJacobi.pathActionSet (fun y v => ‖v‖ ^ 2 / 4 + V y ^ 2) 0 {0} x)
    (PDEBase.HamiltonJacobi.maximalSubsolution (fun y p => ‖p‖ - V y) 0 x)
```

**Proof record:** [[Eikonal-Potential-Maximal-Solution-Formula.proof]]

## Lean dependencies

- [[Maximal-Subsolution-With-Vertex]]
- [[Path-Action-Set]]
<!-- generated:end -->
