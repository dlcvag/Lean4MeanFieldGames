---
type: "theorem"
title: "Maximal subsolutions for the Hamiltonian H(x, p) = |p|"
summary: "For H(x, p) = |p|: the admissible levels are exactly mu >= 0; m_mu(x, y) = mu |x - y| and m_mu(x) = mu |x|; and |x| solves |Du| = 1 away from the origin but is not a supersolution on R^n."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.norm_mem_admissibleSubsolutionLevels_iff", "PDEBase.HamiltonJacobi.metricSubsolution_norm", "PDEBase.HamiltonJacobi.maximalSubsolution_norm", "PDEBase.HamiltonJacobi.norm_isStaticViscositySolution_eikonal_punctured", "PDEBase.HamiltonJacobi.norm_not_isStaticViscositySupersolution_eikonal_univ"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $H(x, p) = \Vert p \Vert$ on $\mathbb{R}^n \times \mathbb{R}^n$.

1. A level $\mu \in \mathbb{R}$ is admissible ([[Admissible-Subsolution-Levels]]), that is, $\Vert Dv \Vert = \mu$ has a Lipschitz viscosity subsolution on $\mathbb{R}^n$, if and only if $\mu \ge 0$.
2. For $\mu \ge 0$ and all $x, y$, the [[Metric-Subsolution-Function]] is $m_\mu(x, y) = \mu \Vert x - y \Vert$, and the [[Maximal-Subsolution-With-Vertex]] is $m_\mu(x) = \mu \Vert x \Vert$.
3. The function $x \mapsto \Vert x \Vert$ is a [[Static-Viscosity-Solution]] of $\Vert Du \Vert - 1 = 0$ in $\mathbb{R}^n \setminus \{ 0 \}$.
4. The function $x \mapsto \Vert x \Vert$ is not a [[Static-Viscosity-Supersolution]] of $\Vert Du \Vert - 1 = 0$ on $\mathbb{R}^n$.

## Why it matters

It is the model example of Section 2.6: the maximal subsolution with a vertex is the cone $\mu \Vert x \Vert$, the metric $m_1$ is the Euclidean distance, and for $\mu > 0$, $m_\mu$ is a solution away from the vertex but not at it, so it is a global subsolution and not a global solution. For $\mu = 0$ there is no such failure: $m_0 = 0$ is a solution everywhere.

## Proof idea

Item 1: $v = 0$ is a subsolution for $\mu \ge 0$; for $\mu < 0$, a Lipschitz subsolution would have a differentiability point (Rademacher), where $\Vert \nabla v \Vert \le \mu < 0$ is impossible. Item 2: every Lipschitz subsolution of $\Vert Dv \Vert \le \mu$ is $\mu$-Lipschitz, so $v(x) - v(y) \le \mu \Vert x - y \Vert$, and $w(z) = \mu \Vert z - y \Vert$ is a subsolution attaining the bound. Item 3: away from $0$ the norm is differentiable with gradient of norm $1$. Item 4: the zero function touches $\Vert x \Vert$ from below at $0$, and $\Vert 0 \Vert - 1 < 0$.

## Fidelity

1. Tran (2021), Example 2.42, label `ex: m-mu`, `chapter2-HJ.tex`, lines 1548–1569.
2. Differences from the book:
   - The book says $\mu_* = 0$; item 1 is the more precise statement that the admissible levels are exactly $[0, \infty)$, which gives $\mu_* = 0$ and that $\mu_*$ is attained.
   - The book states $m_\mu(x) = \mu \vert x \vert$; item 2 also gives the two-point function of Definition 2.44.
   - The book says $m_1$ "fails the supersolution test at $x = 0$", which is item 4; item 3, that it is a solution away from $0$, is Theorem 2.39 for this $H$, which the book does not state here and which the library has not proved in general ([[Maximal-Subsolution-Lipschitz]]).
   - No dimension restriction: items 1, 2 and 4 hold for every $n$, and for $n = 0$ item 3 is about the empty set.
   This is the full statement of the example.
3. Vacuity check: there are no hypotheses beyond $\mu \ge 0$ in item 2. Junk values: for $\mu \ge 0$ the supremum defining $m_\mu$ is over a nonempty set bounded above, so it is genuine.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 2.42.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

**Lean:** `PDEBase.HamiltonJacobi.norm_mem_admissibleSubsolutionLevels_iff`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

```lean
PDEBase.HamiltonJacobi.norm_mem_admissibleSubsolutionLevels_iff {n : ℕ} {μ : ℝ} :
  (μ ∈ PDEBase.HamiltonJacobi.admissibleSubsolutionLevels fun x p => ‖p‖) ↔ 0 ≤ μ
```

**Proof record:** [[Norm-Hamiltonian-Maximal-Subsolution.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Metric-Subsolution-Function]]
- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
