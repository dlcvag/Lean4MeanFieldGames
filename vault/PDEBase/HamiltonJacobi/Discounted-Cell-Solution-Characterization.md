---
type: "theorem"
title: "The discounted cell solution is the unique bounded continuous solution, and it is periodic"
summary: "For lambda > 0, the discounted cell solution v^lambda(., p) is continuous, bounded, a viscosity solution of lambda v + H(y, p + Dv) = 0, Z^n-periodic, and equal to every bounded continuous solution of that equation."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.continuous_discountedCellSolution", "PDEBase.HamiltonJacobi.isBounded_range_discountedCellSolution", "PDEBase.HamiltonJacobi.isStaticViscositySolution_discountedCellSolution", "PDEBase.HamiltonJacobi.eq_discountedCellSolution", "PDEBase.HamiltonJacobi.isPeriodic_discountedCellSolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $p \in \mathbb{R}^n$, $\lambda > 0$, and let $v^\lambda(\cdot, p)$ be the [[Discounted-Cell-Solution]]. Then:

1. $v^\lambda(\cdot, p)$ is continuous;
2. $v^\lambda(\cdot, p)$ has bounded range;
3. $v^\lambda(\cdot, p)$ is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda v + H(y, p + Dv) = 0$;
4. every continuous $w : \mathbb{R}^n \to \mathbb{R}$ with bounded range that is a static viscosity solution on $\mathbb{R}^n$ of the same equation equals $v^\lambda(\cdot, p)$;
5. $v^\lambda(\cdot, p)$ is [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]].

## Why it matters

These are the properties by which the rest of the library uses $v^\lambda(\cdot, p)$, without opening the definition: it is the book's $v^\lambda(y, p)$, a periodic solution on the torus read on $\mathbb{R}^n$.

## Proof idea

Parts 1–3 are the defining property of the choice, which holds because a solution exists ([[Discounted-Cell-Unique]]). Part 4 is the uniqueness half of the same result. For part 5, the translate $y \mapsto v^\lambda(y + k, p)$ by an integer vector $k$ is again a bounded continuous solution, because $H$ is periodic in $y$ and the sub- and superdifferentials translate; by part 4 it equals $v^\lambda(\cdot, p)$.

## Fidelity

1. Tran (2021), Section 4.7, `chapter-periodic.tex`, lines 2429–2434, where $v^\lambda(y, p)$ is introduced as the unique solution of `eq: discount E-p` on $\mathbb{T}^n$.
2. Differences from the book:
   - The book's $v^\lambda$ is a function on the torus; here it is a function on $\mathbb{R}^n$, and part 5 recovers its periodicity.
   - Part 4 states uniqueness among all bounded continuous solutions on $\mathbb{R}^n$, periodic or not, which is stronger than uniqueness on the torus.
   - The book states these facts in passing, not as a numbered statement.
3. Vacuity check: every statement assumes $\lambda > 0$, so the junk value $0$ for $\lambda \le 0$ never enters. The hypotheses are satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$, where $v^\lambda(\cdot, 0) = 0$). No integral, infimum, supremum or division appears; the differentials are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns lines 2429–2434.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates`

**Lean:** `PDEBase.HamiltonJacobi.continuous_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

```lean
PDEBase.HamiltonJacobi.continuous_discountedCellSolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
  (p : EuclideanSpace ℝ (Fin n)) :
  Continuous (PDEBase.HamiltonJacobi.discountedCellSolution hH lam p)
```

**Proof record:** [[Discounted-Cell-Solution-Characterization.proof]]

## Lean dependencies

- [[Discounted-Cell-Solution]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
