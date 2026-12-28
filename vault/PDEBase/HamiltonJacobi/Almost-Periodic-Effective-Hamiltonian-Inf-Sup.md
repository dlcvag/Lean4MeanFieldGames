---
type: "theorem"
title: "Inf and sup formulas for the almost periodic effective Hamiltonian"
summary: "Under the standing assumptions of Chapter 5, Hbar(p) is the infimum of the levels c for which H(y, p + Dv) <= c has a bounded uniformly continuous viscosity subsolution, the supremum of the levels for supersolutions, and the same infimum over bounded Lipschitz subsolutions."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isLUB_almostPeriodicEffectiveHamiltonian", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], $p \in \mathbb{R}^n$, and let $\overline{H}$ be the [[Almost-Periodic-Effective-Hamiltonian]].

1. $\overline{H}(p)$ is the greatest lower bound of the set of $c \in \mathbb{R}$ for which some bounded uniformly continuous $v$ is a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of $H(y, p + Dv) - c = 0$.
2. $\overline{H}(p)$ is the least upper bound of the set of $c$ for which some bounded uniformly continuous $v$ is a [[Static-Viscosity-Supersolution]] on $\mathbb{R}^n$ of $H(y, p + Dv) - c = 0$.
3. Item 1 holds with "bounded and Lipschitz" in place of "bounded and uniformly continuous".

## Why it matters

These formulas describe $\overline{H}$ through sub- and supersolutions, without approximate correctors, and give the bounds of [[Almost-Periodic-Effective-Hamiltonian-Bounds]] at once. In the convex case they lead to the inf-sup formula of [[Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup]].

## Proof idea

The approximate correctors of [[Almost-Periodic-Cell-Constant]] put $\overline{H}(p) + \delta$ in the first set and $\overline{H}(p) - \delta$ in the second for every $\delta > 0$. If a bounded subsolution had level $c < \overline{H}(p)$, comparison with an approximate corrector at a level between $c$ and $\overline{H}(p)$, as in the uniqueness proof of Theorem 5.7, contradicts boundedness; the same for supersolutions. Item 3: a bounded continuous subsolution is Lipschitz by coercivity.

## Fidelity

Tran (2021), Theorem 5.13 (`thm: AP formula H bar 1`), `chapter-almostperiodic.tex`, statement lines 523–530, the Lipschitz variant lines 532–537, proof lines 539–560. The book writes $\inf$ and $\sup$; the Lean writes greatest lower and least upper bounds, which say the same and cannot take a junk value. The bounds need not be attained.

Vacuity check: the sets are nonempty, since they contain $\overline{H}(p) \pm \delta$. Greatest lower and least upper bounds are statements about order, with no junk value. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (p : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    {c |
      ∃ v,
        Bornology.IsBounded (Set.range v) ∧
          UniformContinuous v ∧
            PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ
              (fun y x q => H y (p + q) - c) v}
    (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
