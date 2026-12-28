---
type: "theorem"
title: "Existence and uniqueness of the almost periodic cell constant"
summary: "Under the standing assumptions of Chapter 5, for each p there is exactly one c such that delta-approximate correctors exist at level c for every delta > 0; it is the almost periodic effective Hamiltonian Hbar(p)."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant", "PDEBase.HamiltonJacobi.isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian", "PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicCell"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]] and $p \in \mathbb{R}^n$.

1. There is exactly one $c \in \mathbb{R}$ that is a [[Almost-Periodic-Approximate-Corrector|cell constant at $p$]]: for every $\delta > 0$ there is a bounded uniformly continuous viscosity solution $w$ of $c - \delta \le H(y, p + Dw) \le c + \delta$ in $\mathbb{R}^n$.
2. The [[Almost-Periodic-Effective-Hamiltonian]] $\overline{H}(p)$ is a cell constant at $p$.
3. Every cell constant at $p$ equals $\overline{H}(p)$.

## Why it matters

This is what makes Definition 5.8 meaningful, and item 2 is the form used in every later proof: approximate correctors exist at the level $\overline{H}(p)$.

## Proof idea

Existence: by [[Almost-Periodic-Discounted-Oscillation]], $w^\lambda = v^\lambda - v^\lambda(0)$ satisfies $\lambda \lvert w^\lambda \rvert \to 0$ uniformly, and $-\lambda v^\lambda(0)$ is bounded, so along a subsequence it tends to some $c$; then $w^\lambda$ is a $\delta$-approximate corrector at level $c$ for small $\lambda$. Uniqueness: if $c_1 < c_2$ were both cell constants, take $\delta$ with $c_1 + \delta < c_2 - \delta$; a bounded subsolution at level $c_1 + \delta$ is Lipschitz by coercivity, and comparison with the supersolution at level $c_2 - \delta$ gives $w_1 + C \le w_2$ for every constant $C$, which contradicts boundedness. Items 2 and 3 follow from item 1.

## Fidelity

Tran (2021), Theorem 5.7 (`thm: AP H bar`), `chapter-almostperiodic.tex`, statement lines 238–245, proof lines 248–275, and Definition 5.8, lines 277–289. The comparison step the book leaves implicit (lines 272 and 557) uses the Lipschitz bound of a bounded continuous subsolution supplied by coercivity (`exists_lipschitz_of_subsolution` in the library).

Vacuity check: item 1 is an existence and uniqueness statement, not implied by the hypotheses' form; items 2 and 3 are about the choice operator of [[Almost-Periodic-Effective-Hamiltonian]] and are exactly what makes its value meaningful. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicCell`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant`, in `PDEBase.HamiltonJacobi.AlmostPeriodicCell`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (p : EuclideanSpace ℝ (Fin n)) : ∃! c, PDEBase.HamiltonJacobi.IsAlmostPeriodicCellConstant H p c
```

**Proof record:** [[Almost-Periodic-Cell-Constant.proof]]

## Lean dependencies

- [[Almost-Periodic-Approximate-Corrector]]
- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
