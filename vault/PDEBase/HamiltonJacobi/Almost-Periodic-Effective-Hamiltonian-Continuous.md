---
type: "theorem"
title: "The almost periodic effective Hamiltonian is continuous"
summary: "Under the standing assumptions of Chapter 5, the almost periodic effective Hamiltonian Hbar is continuous on R^n."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-15"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]]. Then the [[Almost-Periodic-Effective-Hamiltonian]] $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ is continuous.

## Why it matters

Continuity of $\overline{H}$ is needed for the effective equation $u_t + \overline{H}(Du) = 0$ to be well posed, which is part of almost periodic homogenization (Theorem 5.11 of the book).

## Proof idea

Fix $R$ and $p, q \in B(0, R)$. A $\delta$-approximate corrector $w$ at $p$ ([[Almost-Periodic-Cell-Constant]]) is Lipschitz with a constant $C(R)$, by coercivity. Since $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R + C(R) + 1)$ with a modulus $\omega_R$, $w$ is a subsolution of $H(y, q + Dw) \le \overline{H}(p) + \delta + \omega_R(\lvert p - q \rvert)$, so $\overline{H}(q) \le \overline{H}(p) + \delta + \omega_R(\lvert p - q \rvert)$ by [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]. Let $\delta \to 0$ and exchange $p$ and $q$.

## Fidelity

Tran (2021), Theorem 5.15 (`thm: AP  H bar continuous`), `chapter-almostperiodic.tex`, statement lines 587–591, proof lines 593–613. The book's proof gives a modulus of continuity on each ball; the Lean states continuity, which is what the theorem says.

Vacuity check: the conclusion is about the genuine effective Hamiltonian, whose values are cell constants ([[Almost-Periodic-Cell-Constant]]). No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H) :
  Continuous (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Continuous.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
