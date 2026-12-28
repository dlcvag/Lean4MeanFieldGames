---
type: "definition"
title: "Maximal subsolution with a vertex at the origin"
summary: "m_mu(x) = m_mu(x, 0), the supremum of v(x) - v(0) over the Lipschitz viscosity subsolutions v of H(x, Dv) = mu on R^n."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mu \in \mathbb{R}$. The **maximal subsolution with vertex $0$** is
$$
m_\mu(x) = m_\mu(x, 0) = \sup \{ v(x) - v(0) \,:\, v \text{ a global Lipschitz subsolution of } H(x, Dv) = \mu \},
$$
for $x \in \mathbb{R}^n$, where $m_\mu(x, y)$ is the [[Metric-Subsolution-Function]]. This is the supremum of a set of real numbers, with Lean's value $0$ when that set is empty, which happens exactly when $\mu$ is not an admissible level ([[Admissible-Subsolution-Levels]]), or not bounded above. So $m_\mu$ is the constant $0$ at a level that is not admissible.

## Why it matters

When $\mu$ is an admissible level and $H$ is a [[Coercive-Static-Hamiltonian]], it is the largest Lipschitz subsolution of $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{0\}$ vanishing at $0$ ([[Maximal-Subsolution-Global-Characterization]]), and it is Lipschitz ([[Maximal-Subsolution-Lipschitz]]). For $H(x, p) = \Vert p \Vert$ the admissible levels are the $\mu \ge 0$, and for these $m_\mu(x) = \mu \Vert x \Vert$ ([[Norm-Hamiltonian-Maximal-Subsolution]]). At a level that is not admissible there may be no subsolution at all: for $n = 1$, $H(x, p) = \lvert p \rvert$ and $\mu = -1$, there is none, and the definition gives the constant $0$, which is not a subsolution and is not $\mu \Vert x \Vert$. It is the building block of the metric problems and of the representation of solutions in Section 2.6 of Tran.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 2.38, `chapter2-HJ.tex`, lines 1485–1491, with the identity $m_\mu(x) = m_\mu(x, 0)$ at line 1629.
2. Differences from the book: the book defines $m_\mu(x)$ as the supremum of $u(x)$ over the Lipschitz viscosity subsolutions $u$ of the pointed problem `eq:max sub`, $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{0\}$ with $u(0) = 0$. The definition here is the form of Corollary 2.41, the supremum of $v(x) - v(0)$ over global Lipschitz subsolutions on $\mathbb{R}^n$. The two agree when $n > 0$ and $H$ is a [[Coercive-Static-Hamiltonian]] convex in $p$, which is the book's standing assumption `con:H-maximal-sub-coercive` (lines 1464–1470): this is `PDEBase.HamiltonJacobi.metricSubsolution_eq_sSup_punctured`, in [[Maximal-Subsolution-Global-Characterization]]. Outside those assumptions they may differ. As for [[Metric-Subsolution-Function]], $\mu$ is any real number and the value is Lean's $0$ when the set is empty or unbounded above.
3. The definition was moved unchanged from `PDEBase.HamiltonJacobi.MetricSubsolutions` to `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Definition 2.38.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution`, in `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
  (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
