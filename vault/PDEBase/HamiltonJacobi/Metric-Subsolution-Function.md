---
type: "definition"
title: "The metric function m_mu(x, y)"
summary: "m_mu(x, y), the supremum of v(x) - v(y) over the Lipschitz viscosity subsolutions v of H(x, Dv) = mu on R^n, with Lean's value 0 where the set is empty or unbounded."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.metricSubsolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mu \in \mathbb{R}$. For $x, y \in \mathbb{R}^n$,
$$
m_\mu(x, y) = \sup \{ v(x) - v(y) \,:\, v \text{ a global Lipschitz subsolution of } H(x, Dv) = \mu \},
$$
with the global Lipschitz subsolutions of [[Admissible-Subsolution-Levels]]: the supremum of a set of real numbers, with Lean's value $0$ when the set is empty (the level $\mu$ is not admissible) or not bounded above.

## Why it matters

For $H$ a [[Coercive-Static-Hamiltonian]] and $\mu$ admissible, the set is nonempty and bounded above (`PDEBase.HamiltonJacobi.metricSubsolution_bddAbove`), so $m_\mu$ is a genuine supremum. Then $x \mapsto m_\mu(x, y)$ vanishes at $y$, is Lipschitz and is a global subsolution ([[Maximal-Subsolution-Lipschitz]], [[Maximal-Subsolution-Global-Characterization]]), and $m_\mu$ satisfies the triangle inequality ([[Metric-Subsolution-Triangle-Inequality]]). With $y = 0$ it is the maximal subsolution with a vertex at the origin ([[Maximal-Subsolution-With-Vertex]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 2.44, `chapter2-HJ.tex`, lines 1621–1627.
2. Differences from the book: the book fixes $\mu \ge \mu_*$; the definition takes any $\mu$, and when $\mu$ is not admissible the set is empty and the value is Lean's $0$. The theorems that use it assume $\mu$ admissible, which for coercive $H$ is the book's $\mu \ge \mu_*$ except possibly at $\mu = \mu_*$ itself (the book's Definition 2.38 allows $\mu = \mu_*$; whether $\mu_*$ is admissible is not settled in the library). The book's "subsolution to `eq:global sub`" is a Lipschitz viscosity subsolution on $\mathbb{R}^n$, as here.
3. The definition was moved unchanged from `PDEBase.HamiltonJacobi.MetricSubsolutions` to `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Definition 2.44. Misprint 16 (labels `eq:metric pb` and `eq: triangle ineq` reused in Chapter 7) does not affect the meaning.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.metricSubsolution`, in `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.metricSubsolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
  (x y : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
