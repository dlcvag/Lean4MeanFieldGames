---
type: "theorem"
title: "The effective Hamiltonian as the least subsolution level and the greatest supersolution level"
summary: "The effective Hamiltonian at p is the least c for which H(y, p + Dv) <= c has a continuous periodic viscosity subsolution, and the greatest c for which H(y, p + Dv) >= c has a continuous periodic viscosity supersolution."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $p \in \mathbb{R}^n$, and $\overline{H}$ its [[Effective-Hamiltonian]].

1. Let $A_p$ be the set of $c \in \mathbb{R}$ for which some continuous [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] $v$ is a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of $H(y, p + Dv) - c = 0$, that is, $H(y, p + Dv) \le c$ in the viscosity sense. Then $\overline{H}(p)$ is the least element of $A_p$.
2. Let $B_p$ be the set of $c$ for which some continuous $\mathbb{Z}^n$-periodic $v$ is a [[Static-Viscosity-Supersolution]] on $\mathbb{R}^n$ of $H(y, p + Dv) - c = 0$. Then $\overline{H}(p)$ is the greatest element of $B_p$.

## Why it matters

These formulas characterize $\overline{H}$ by sub- and supersolutions alone, without solving the cell problem. They are the starting point of the inf-max formula for convex $H$ ([[Effective-Hamiltonian-Inf-Max]]).

## Proof idea

The cell solution puts $\overline{H}(p)$ in both sets. If a periodic subsolution $v_1$ had level $c < \overline{H}(p)$, comparison of $v_1 + C$ with the Lipschitz cell solution for $\delta w + H(y, p + Dw) = \tfrac12(c + \overline{H}(p))$, as in [[Cell-Constant-Uniqueness]], would give $v_1 + C \le v$ for every $C$, which is absurd. For supersolutions, which need not be Lipschitz, the roles are exchanged, and the cell solution is the Lipschitz subsolution in the comparison.

## Fidelity

1. Tran (2021), Theorem 4.11, label `General representation for effective H`, `chapter-periodic.tex`, statement lines 742–749, proof lines 751–771. The second formula is the part the book proves "in a similar way".
2. Differences from the book:
   - The book writes the two formulas with $\inf$ and $\sup$; the Lean states that they are attained, as least and greatest elements, which is stronger and is what the proof shows.
   - $v \in C(\mathbb{T}^n)$ is a continuous $\mathbb{Z}^n$-periodic function on $\mathbb{R}^n$, and "in the viscosity sense" is the differential form.
3. Vacuity check: the sets contain $\overline{H}(p)$, so they are nonempty; least and greatest elements are statements about membership and order, with no junk value of $\inf$ or $\sup$. The differentials are sets. No integral or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.11.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  IsLeast
    {c |
      ∃ v,
        Continuous v ∧
          AnalysisBase.Domains.IsPeriodic v ∧
            PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ
              (fun y x q => H y (p + q) - c) v}
    (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p)
```

**Proof record:** [[Effective-Hamiltonian-Inf-Sup.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
