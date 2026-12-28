---
type: "theorem"
title: "The almost periodic effective Hamiltonian is even when H is convex and even in p"
summary: "If H satisfies the standing assumptions of Chapter 5 and p -> H(y, p) is convex and even for every y, then Hbar(-p) = Hbar(p) for every p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-21"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], with $p \mapsto H(y, p)$ convex and even ($H(y, -p) = H(y, p)$) for every $y$. Then the [[Almost-Periodic-Effective-Hamiltonian]] satisfies $\overline{H}(-p) = \overline{H}(p)$ for every $p \in \mathbb{R}^n$.

## Why it matters

Evenness of $\overline{H}$ is not automatic for nonconvex $H$ (Section 4.6 of the book); in the convex case it follows from the inf-sup formula.

## Proof idea

By [[Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup]]: if $\varphi$ is $C^1$ and bounded uniformly continuous with $H(y, p + D\varphi) \le c$ everywhere, then $-\varphi$ satisfies $H(y, -p + D(-\varphi)) = H(y, p + D\varphi) \le c$ by evenness. So the two sets of levels coincide, and so do their greatest lower bounds.

## Fidelity

Tran (2021), Corollary 5.21 (`coro: AP H bar even`), `chapter-almostperiodic.tex`, lines 741–745. The book calls it an immediate consequence of the inf-sup formula.

Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$) and the conclusion is an equality of genuine values of $\overline{H}$. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (heven : ∀ (y p : EuclideanSpace ℝ (Fin n)), H y (-p) = H y p) (p : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH (-p) =
    PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Even.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
