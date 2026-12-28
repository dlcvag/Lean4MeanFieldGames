---
type: "definition"
title: "Approximate correctors and cell constants of the almost periodic cell problem"
summary: "A delta-approximate corrector at level c is a bounded uniformly continuous viscosity solution of c - delta <= H(y, p + Dw) <= c + delta in R^n; c is a cell constant at p if such correctors exist for every delta > 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCellConstant"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $p \in \mathbb{R}^n$ and $c, \delta \in \mathbb{R}$.

1. A function $w : \mathbb{R}^n \to \mathbb{R}$ is a **$\delta$-approximate corrector at level $c$** if $w$ is bounded and uniformly continuous, $w$ is a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of $H(y, p + Dw) - (c + \delta) = 0$, and $w$ is a [[Static-Viscosity-Supersolution]] on $\mathbb{R}^n$ of $H(y, p + Dw) - (c - \delta) = 0$. In short, $c - \delta \le H(y, p + Dw) \le c + \delta$ in the viscosity sense.
2. $c$ is a **cell constant at $p$** if for every $\delta > 0$ there is a $\delta$-approximate corrector at level $c$.

## Why it matters

In the almost periodic setting the cell problem $H(y, p + Dv) = c$ need not have a bounded solution, even for $n = 1$ ([[Quasi-Periodic-Hamiltonian-Example]]). Approximate correctors replace correctors, and the unique cell constant defines the effective Hamiltonian ([[Almost-Periodic-Cell-Constant]], [[Almost-Periodic-Effective-Hamiltonian]]).

## Behaviour

A bounded uniformly continuous solution of the cell problem at level $c$ is a $\delta$-approximate corrector for every $\delta \ge 0$, so a periodic [[Cell-Constant]] is a cell constant in this sense. Adding a constant to $w$ keeps it a corrector at the same level.

## Fidelity

Tran (2021), Theorem 5.7, equation `eq: AP corrector`, `chapter-almostperiodic.tex`, lines 238–245, and Definition 5.8, lines 277–289, where the book says the $\delta$-approximate correctors are in $\mathrm{BUC}(\mathbb{R}^n)$. The two-sided inequality is written as a subsolution at the upper level and a supersolution at the lower level, which is what the book's inequality in the viscosity sense means. Moved unchanged from `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted` and `PDEBase.HamiltonJacobi.AlmostPeriodicCell` to `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell` on 13 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: for $H(y, p) = \lvert p \rvert^2$, $p = 0$ and $c = 0$, $w = 0$ is a corrector for every $\delta \ge 0$, and no $w$ is one at level $c = 1$ with $\delta = 1/2$. No derivative appears (the viscosity notions use sub- and superdifferentials), and no integral or division.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector`, in `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
  (c δ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
