---
type: "theorem"
title: "Triangle inequality for the metric function m_mu"
summary: "For a coercive Hamiltonian and an admissible level mu, m_mu(x, z) <= m_mu(x, y) + m_mu(y, z) for all x, y, z."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.metricSubsolution_triangle"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]], let $\mu$ be an admissible level ([[Admissible-Subsolution-Levels]]), and let $m_\mu(x, y)$ be the [[Metric-Subsolution-Function]]. Then for all $x, y, z \in \mathbb{R}^n$,
$$
m_\mu(x, z) \le m_\mu(x, y) + m_\mu(y, z).
$$

## Why it matters

With $m_\mu(y, y) = 0$ ([[Maximal-Subsolution-Lipschitz]]), $m_\mu$ vanishes on the diagonal and satisfies the directed triangle inequality, the structure of the metric problem, which the representation formulas of Tran's Section 2.6 express through the Lagrangian. It need not be nonnegative, so it need not be a distance even in the asymmetric sense: for $n = 1$, $H(x, p) = \lvert p - 1 \rvert$ and $\mu = 0$, the Lipschitz subsolutions are exactly the functions $v(x) = x + c$, so $m_0(x, y) = x - y$ and $m_0(0, 1) = -1$. If $H(x, 0) \le \mu$ for all $x$, the constants are subsolutions and $m_\mu \ge 0$.

## Proof idea

For every global Lipschitz subsolution $v$, $v(x) - v(z) = (v(x) - v(y)) + (v(y) - v(z)) \le m_\mu(x, y) + m_\mu(y, z)$, where both suprema are genuine because $\mu$ is admissible and $H$ is coercive ([[Maximal-Subsolution-Global-Characterization]]); take the supremum over $v$.

## Fidelity

1. Tran (2021), Theorem 2.45(ii), label `thm: properties of metric problem`, display `eq: triangle ineq`, `chapter2-HJ.tex`, lines 1638–1656; proof lines 1663–1683. Standing assumption `con:H-maximal-sub-coercive` (lines 1464–1470).
2. Differences from the book:
   - **Only part (ii) of Theorem 2.45.** Part (i) states that $x \mapsto m_\mu(x, y)$ is Lipschitz and is the maximal solution of the metric problem $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{ y \}$, $u(y) = 0$. Its Lipschitz property and $m_\mu(y, y) = 0$ are [[Maximal-Subsolution-Lipschitz]], its subsolution property and maximality among subsolutions are [[Maximal-Subsolution-Global-Characterization]], and that it is a solution in $\mathbb{R}^n \setminus \{ y \}$ is also [[Maximal-Subsolution-Lipschitz]]. So Theorem 2.45 is covered in full, for admissible $\mu$.
   - The book assumes convexity of $H$ in $p$ and $\mu \ge \mu_*$; the Lean does not use convexity, and assumes $\mu$ admissible (see [[Metric-Subsolution-Function]] for $\mu = \mu_*$).
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert$ and $\mu = 1$, where $m_1(x, y) = \Vert x - y \Vert$ ([[Norm-Hamiltonian-Maximal-Subsolution]]). Junk values: the three suprema are genuine, as in [[Maximal-Subsolution-Lipschitz]].
4. Misprints: misprint 16 of `paper_registry/misprints/Tran2021.md` (the labels `eq:metric pb` and `eq: triangle ineq` are reused in Chapter 7) concerns the labels only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions`

**Lean:** `PDEBase.HamiltonJacobi.metricSubsolution_triangle`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.metricSubsolution_triangle {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H)
  (hμ : μ ∈ PDEBase.HamiltonJacobi.admissibleSubsolutionLevels H)
  (x y z : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.metricSubsolution H μ x z ≤
    PDEBase.HamiltonJacobi.metricSubsolution H μ x y +
      PDEBase.HamiltonJacobi.metricSubsolution H μ y z
```

**Proof record:** [[Metric-Subsolution-Triangle-Inequality.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Metric-Subsolution-Function]]
<!-- generated:end -->
