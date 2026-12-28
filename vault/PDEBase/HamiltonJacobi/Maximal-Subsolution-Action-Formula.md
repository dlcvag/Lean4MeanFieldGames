---
type: "theorem"
title: "Action formula for the maximal subsolution with a vertex"
summary: "For H uniformly continuous on slabs, convex and uniformly superlinear in p, with Legendre transform L, and μ ≥ μ_*: the maximal subsolution m_μ(x) is the infimum of ∫₀ᵗ (L(γ, γ') + μ) ds over t > 0 and absolutely continuous paths from 0 to x."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "maximal-subsolution", "optimal-control"]
aliases: ["Theorem 2.47 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-2-47-ACTION-FORMULA"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

- (bounded on slabs) for every $R > 0$ there is $M$ with $\lvert H(x, q)\rvert \le M$ whenever $\lvert q\rvert < R$;
- (uniformly continuous on slabs) for every $R > 0$, $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$;
- (convex) $q \mapsto H(x, q)$ is convex for every $x$;
- (uniformly superlinear) for every $K \in \mathbb{R}$ there is $R$ with $K \lvert q\rvert \le H(x, q)$ whenever $\lvert q\rvert \ge R$, for all $x$.

Let $L$ be the [[Lagrangian-Of-Hamiltonian]], let $\mu_*$ be the critical level of [[Admissible-Subsolution-Levels]], and let $\mu \ge \mu_*$. Then for every $x \in \mathbb{R}^n$ the [[Maximal-Subsolution-With-Vertex]] $m_\mu(x)$ is the greatest lower bound of the [[Path-Action-Set]] of $L$, $\mu$, $\{0\}$ and $x$:
$$
m_\mu(x) = \inf \Bigl\{ \int_0^t \bigl( L(\gamma(s), \gamma'(s)) + \mu \bigr)\,ds \,:\, t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) = 0,\ \gamma(t) = x \Bigr\}.
$$

## Why it matters

It identifies the maximal subsolution, defined by a supremum over subsolutions, with the value function of an optimal control problem in free time, so that $m_\mu(x)$ is the least cost of travelling from $0$ to $x$. It is the formula behind the metric $m_\mu(x, y)$ of [[Metric-Subsolution-Function]] and its triangle inequality ([[Metric-Subsolution-Triangle-Inequality]]), and the model for [[Maximal-Subsolution-On-Set-Action-Formula]].

## Proof idea

The book's proof has two steps. First, every Lipschitz subsolution $u$ with $u(0) = 0$ is at most every action: mollify $u$ to $u^\varepsilon$ with $H(x, Du^\varepsilon) \le \mu + \omega(\varepsilon)$, use $L(x, v) + H(x, p) \ge p \cdot v$ along the path, integrate and let $\varepsilon \to 0$. So $m_\mu$ is at most the infimum $w$. Second, $w$ is a subsolution: it satisfies a dynamic programming principle, and testing it along straight paths $s \mapsto x - te + se$ gives $D\phi(x)\cdot e - L(x, e) \le \mu$ for every $e$, whose supremum over $e$ is $H(x, D\phi(x)) \le \mu$; with $w(0) = 0$ this gives $w \le m_\mu$.

## Fidelity

1. Tran (2021), Theorem 2.47, label `thm: representation of m-mu`, `chapter2-HJ.tex`, lines 1719–1727, under `con:H-maximal-sub-superlinear` (lines 1708–1714); proof lines 1730–1808.
2. Differences from the book:
   - The hypotheses are the book's `con:H-maximal-sub-superlinear`, written out as in [[Action-Inequality-Lipschitz-Curves]]: "$H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R$" as the first two items, and $\lim_{\lvert p\rvert \to \infty} \inf_x H(x, p)/\lvert p\rvert = +\infty$ as the last.
   - The equality is stated as "$m_\mu(x)$ is the greatest lower bound of the set", which needs no convention for an empty set or a set unbounded below; the book's infimum is the same number.
   - $m_\mu$ is the library's [[Maximal-Subsolution-With-Vertex]], the supremum of $v(x) - v(0)$ over global Lipschitz subsolutions; it equals the book's Definition 2.38 by Corollary 2.41 ([[Maximal-Subsolution-Global-Characterization]]).
   - The infimum leaves out paths along which $L(\gamma, \gamma')$ is not integrable, whose action is $+\infty$ ([[Path-Action-Set]]).
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$, where $\mu_* = 0$, $L(x, v) = \lvert v\rvert^2/4$ and, for $\mu \ge 0$, both sides equal $\sqrt{\mu}\,\lvert x\rvert = \inf_{t > 0} (\lvert x\rvert^2/(4t) + \mu t)$; the set is nonempty for every $x$ (straight paths). $L$ is finite under superlinearity, so `lagrangianOfHamiltonian` takes no junk value.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.47.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |H x q| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x q : EuclideanSpace ℝ (Fin n)), R ≤ ‖q‖ → K * ‖q‖ ≤ H x q) {μ : ℝ}
  (hμ : PDEBase.HamiltonJacobi.criticalSubsolutionLevel H ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    (PDEBase.HamiltonJacobi.pathActionSet (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H) μ {0}
      x)
    (PDEBase.HamiltonJacobi.maximalSubsolution H μ x)
```

**Proof record:** [[Maximal-Subsolution-Action-Formula.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Path-Action-Set]]
<!-- generated:end -->
