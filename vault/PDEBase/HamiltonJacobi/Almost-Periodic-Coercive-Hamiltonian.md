---
type: "definition"
title: "Standing assumptions of Chapter 5: almost periodic and coercive Hamiltonian"
summary: "H(y, p) is almost periodic in y in the sense of Definition 5.3, and H(y, p) tends to infinity as |p| tends to infinity, uniformly in y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.mk"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. Then $H$ satisfies the **standing assumptions of Chapter 5** if

1. $H$ is [[Almost-Periodic-Hamiltonian|almost periodic in the space variable]] $y$; and
2. $H$ is uniformly coercive: for every $M \in \mathbb{R}$ there is $R$ such that $H(y, p) \ge M$ for all $y$ and all $p$ with $\lvert p \rvert \ge R$.

## Why it matters

These are the hypotheses of every result of Chapter 5 of Tran's book: almost periodic homogenization, the approximate correctors ([[Almost-Periodic-Cell-Constant]]) and the effective Hamiltonian ([[Almost-Periodic-Effective-Hamiltonian]]). They replace the periodicity of [[Periodic-Coercive-Hamiltonian]].

## Behaviour

Every continuous $\mathbb{Z}^n$-periodic coercive Hamiltonian satisfies them. The Hamiltonian $\lvert p \rvert - (2 - \cos y - \cos(\sqrt 2\, y))$ of [[Quasi-Periodic-Hamiltonian-Example]] satisfies them in dimension one and is not periodic. The assumptions make $H$ bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R$.

## Fidelity

Tran (2021), the standing assumptions `H AP periodic` and `H AP coercive`, `chapter-almostperiodic.tex`, lines 105–113. The book writes coercivity as $\lim_{\lvert p \rvert \to \infty} \inf_y H(y, p) = +\infty$; the Lean's quantified form is the same statement without an infimum. Moved unchanged from `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted` and `PDEBase.HamiltonJacobi.AlmostPeriodicCell` to `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell` on 13 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: satisfiable ($H(y, p) = \lvert p \rvert$) and not always true ($H = 0$ is not coercive). No derivative, integral or junk value occurs.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

- [[Almost-Periodic-Hamiltonian]]
<!-- generated:end -->
