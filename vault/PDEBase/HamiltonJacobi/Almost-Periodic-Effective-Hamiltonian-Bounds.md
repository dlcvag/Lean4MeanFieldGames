---
type: "theorem"
title: "Rough bounds and coercivity of the almost periodic effective Hamiltonian"
summary: "Under the standing assumptions of Chapter 5, inf_y H(y, p) <= Hbar(p) <= sup_y H(y, p) for every p, and Hbar(p) tends to infinity as |p| tends to infinity."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_coercive"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]] and let $\overline{H}$ be the [[Almost-Periodic-Effective-Hamiltonian]].

1. For every $p \in \mathbb{R}^n$, $\inf_{y \in \mathbb{R}^n} H(y, p) \le \overline{H}(p) \le \sup_{y \in \mathbb{R}^n} H(y, p)$.
2. $\overline{H}$ is coercive: for every $M$ there is $R$ with $\overline{H}(p) \ge M$ whenever $\lvert p \rvert \ge R$.

## Why it matters

These are the first properties of $\overline{H}$, used for the well-posedness of the effective equation; they are the almost periodic counterpart of the periodic bounds in [[Effective-Hamiltonian-Properties]].

## Proof idea

Test [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]] with $v = 0$: it is a subsolution at level $\sup_y H(y, p)$ and a supersolution at level $\inf_y H(y, p)$. Coercivity of $\overline{H}$ follows from the lower bound and the uniform coercivity of $H$.

## Fidelity

Tran (2021), Corollary 5.14 (`cor: AP bound H bar`), `chapter-almostperiodic.tex`, statement lines 566–574, proof lines 577–584.

Vacuity check: for fixed $p$ the function $y \mapsto H(y, p)$ is bounded under the standing assumptions, so the infimum and supremum are not junk values. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (p : EuclideanSpace ℝ (Fin n)) :
  ⨅ y, H y p ≤ PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p ∧
    PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p ≤ ⨆ y, H y p
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Bounds.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
