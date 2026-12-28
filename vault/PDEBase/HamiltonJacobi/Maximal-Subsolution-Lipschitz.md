---
type: "theorem"
title: "The maximal subsolution with a vertex is a Lipschitz solution away from its vertex"
summary: "If |p| <= C_mu whenever H(x, p) <= mu, then every continuous subsolution of H(x, Du) = mu is C_mu-Lipschitz, and for an admissible level mu the function x -> m_mu(x, y) vanishes at y, is C_mu-Lipschitz and is at most C_mu |x - y|; for coercive H such a C_mu exists, and x -> m_mu(x, y) is a viscosity solution of H(x, Du) = mu away from y."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_isStaticViscositySolution", "PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySolution", "PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySupersolution", "PDEBase.HamiltonJacobi.metricSubsolution_exists_lipschitzWith", "PDEBase.HamiltonJacobi.metricSubsolution_lipschitzWith", "PDEBase.HamiltonJacobi.metricSubsolution_self", "PDEBase.HamiltonJacobi.metricSubsolution_le_mul_dist", "PDEBase.HamiltonJacobi.lipschitzWith_of_isStaticViscositySubsolution_sub"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, let $\mu \in \mathbb{R}$, and let $C_\mu \ge 0$ be such that $\Vert p \Vert \le C_\mu$ whenever $H(x, p) \le \mu$.

1. Every continuous function $u : \mathbb{R}^n \to \mathbb{R}$ that is a [[Static-Viscosity-Subsolution]] of $H(x, Du) - \mu = 0$ on $\mathbb{R}^n$ is $C_\mu$-Lipschitz.

Suppose moreover that $\mu$ is an admissible level ([[Admissible-Subsolution-Levels]]), and let $m_\mu(x, y)$ be the [[Metric-Subsolution-Function]]. Then for every $y \in \mathbb{R}^n$:

2. $m_\mu(y, y) = 0$;
3. $x \mapsto m_\mu(x, y)$ is $C_\mu$-Lipschitz;
4. $m_\mu(x, y) \le C_\mu \Vert x - y \Vert$ for every $x$.

Suppose now that $H$ is a [[Coercive-Static-Hamiltonian]] and $\mu$ is admissible. Then:

5. a constant $C_\mu$ as above exists, so $x \mapsto m_\mu(x, y)$ is Lipschitz;
6. $x \mapsto m_\mu(x, y)$ is a [[Static-Viscosity-Supersolution]] of $H(x, Du) - \mu = 0$ in $\mathbb{R}^n \setminus \{y\}$;
7. hence $x \mapsto m_\mu(x, y)$ is Lipschitz, vanishes at $y$, and is a [[Static-Viscosity-Solution]] of $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{y\}$ (Theorem 2.45(i); its maximality is [[Maximal-Subsolution-Global-Characterization]]).

With $y = 0$ these are statements about the [[Maximal-Subsolution-With-Vertex]] $m_\mu$: $m_\mu(0) = 0$, $m_\mu$ is Lipschitz, and it is a viscosity solution of $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{0\}$, which is Theorem 2.39.

## Why it matters

These are the regularity half of Tran's Theorem 2.39 and the corresponding part of Theorem 2.45(i). For a [[Coercive-Static-Hamiltonian]] a constant $C_\mu$ exists for every $\mu$, since $\inf_x H(x, p) > \mu$ once $\Vert p \Vert$ is large.

## Proof idea

For item 1: at every point the Fréchet superdifferential of $u$ lies in the ball of radius $C_\mu$, and a continuous function whose superdifferentials are bounded by $C_\mu$ is $C_\mu$-Lipschitz (`AnalysisBase.Convex` results on supergradient bounds). Items 2 to 4: every global Lipschitz subsolution at level $\mu$ is $C_\mu$-Lipschitz by item 1, so $v(x) - v(y) \le C_\mu \Vert x - y \Vert$, and a supremum of $C_\mu$-Lipschitz functions of $x$ that is finite is $C_\mu$-Lipschitz; at $x = y$ every term is $0$, and the set is nonempty because $\mu$ is admissible.

Item 5: coercivity uniform in $x$ bounds the sublevel set $\{H \le \mu\}$. Item 6 is the book's Perron argument: if a $C^1$ function $\varphi$ touched $m_\mu(\cdot, y)$ strictly from below at $x_0 \ne y$ with $H(x_0, D\varphi(x_0)) < \mu$, then on a small ball around $x_0$ that avoids $y$, $H(\cdot, D\varphi) < \mu$ and $\varphi + \varepsilon < m_\mu(\cdot, y)$ on its boundary; replacing $m_\mu(\cdot, y)$ by $\max(m_\mu(\cdot, y), \varphi + \varepsilon)$ on the ball gives a global Lipschitz subsolution whose value at $x_0$ minus its value at $y$ exceeds $m_\mu(x_0, y)$, a contradiction.

## Fidelity

1. Tran (2021), Theorem 2.39, label `thm: maximal subsolution m-mu`, `chapter2-HJ.tex`, lines 1498–1501; the Lipschitz part of its proof at lines 1504–1522. Also the Lipschitz part and $m_\mu(y, y) = 0$ of Theorem 2.45(i), lines 1638–1656. Standing assumption `con:H-maximal-sub-coercive` (lines 1464–1470).
2. Differences from the book:
   - Theorem 2.39 states that $m_\mu \in \mathrm{Lip}(\mathbb{R}^n)$ and that $m_\mu$ is a viscosity solution of $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{0\}$ with $m_\mu(0) = 0$: item 7 with $y = 0$ (`maximalSubsolution_isStaticViscositySolution`). Theorem 2.45(i) is item 7 for any $y$, with maximality in [[Maximal-Subsolution-Global-Characterization]]. The book's proof cites Perron's method (Theorem 1.30, which is for $u + H(x, Du) = 0$); the Lean carries out the same bump construction for $H(x, Du) = \mu$.
   - The book assumes $H$ coercive, $\mathrm{BUC}$ on $\mathbb{R}^n \times B(0, R)$ and convex in $p$, and $\mu \ge \mu_*$. Items 1 to 4 assume only a bound $C_\mu$ on $\{ H \le \mu \}$ and, for items 2 to 4, that $\mu$ is admissible; items 5 to 7 assume $H$ coercive in the book's sense and $\mu$ admissible, and do not use convexity. **One restriction remains:** the book's $\mu \ge \mu_*$ includes $\mu = \mu_*$, which the Lean covers only when $\mu_*$ is admissible, that is when the infimum defining $\mu_*$ is attained. The book does not prove that it is (it would follow from the stability of subsolutions under locally uniform limits and the uniform Lipschitz bound).
   - The definition of $m_\mu$ is the form of Corollary 2.41 ([[Maximal-Subsolution-With-Vertex]]).
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert$, $\mu = 1$, $C_\mu = 1$, where $m_1(x, y) = \Vert x - y \Vert$ ([[Norm-Hamiltonian-Maximal-Subsolution]]). Junk values: for an admissible $\mu$ the supremum defining $m_\mu(x, y)$ is over a nonempty set, bounded above by $C_\mu \Vert x - y \Vert$ by the argument for item 4, so it is genuine.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorems 2.39 and 2.45 (misprint 16 is about labels only).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_isStaticViscositySolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H)
  (hμ : μ ∈ PDEBase.HamiltonJacobi.admissibleSubsolutionLevels H) :
  (∃ K, LipschitzWith K (PDEBase.HamiltonJacobi.maximalSubsolution H μ)) ∧
    PDEBase.HamiltonJacobi.maximalSubsolution H μ 0 = 0 ∧
      PDEBase.HamiltonJacobi.IsStaticViscositySolution (Set.univ \ {0}) (fun x x_1 p => H x p - μ)
        (PDEBase.HamiltonJacobi.maximalSubsolution H μ)
```

**Proof record:** [[Maximal-Subsolution-Lipschitz.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Metric-Subsolution-Function]]
- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
