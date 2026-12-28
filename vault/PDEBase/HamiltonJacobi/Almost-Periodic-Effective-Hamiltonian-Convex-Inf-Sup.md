---
type: "theorem"
title: "Inf-sup formula for the almost periodic effective Hamiltonian, convex case"
summary: "If H satisfies the standing assumptions of Chapter 5 and is convex in p, then Hbar(p) is the infimum over phi in C^1 and BUC of sup_y H(y, p + Dphi(y))."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-18"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], with $p \mapsto H(y, p)$ convex for every $y$, and let $\overline{H}$ be the [[Almost-Periodic-Effective-Hamiltonian]]. For $p \in \mathbb{R}^n$, $\overline{H}(p)$ is the greatest lower bound of the set of $c \in \mathbb{R}$ for which there is a $C^1$, bounded, uniformly continuous $\varphi : \mathbb{R}^n \to \mathbb{R}$ with $H(y, p + D\varphi(y)) \le c$ for every $y$. That is,
$$\overline{H}(p) = \inf_{\varphi \in C^1(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)} \ \sup_{y \in \mathbb{R}^n} H(y, p + D\varphi(y)).$$

## Why it matters

The formula involves only smooth test functions and the Hamiltonian. It gives convexity and evenness of $\overline{H}$ ([[Almost-Periodic-Effective-Hamiltonian-Convex]], [[Almost-Periodic-Effective-Hamiltonian-Even]]) and is the almost periodic counterpart of [[Effective-Hamiltonian-Inf-Max]].

## Proof idea

"$\le$": a $C^1$ function with $H(y, p + D\varphi) \le c$ everywhere is a viscosity subsolution, so [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]] gives $\overline{H}(p) \le c$. "$\ge$": take a Lipschitz $(\theta/2)$-approximate corrector $v$; it satisfies $H(y, p + Dv) \le \overline{H}(p) + \theta/2$ almost everywhere. Mollify: $v^\varepsilon = \eta_\varepsilon * v$ is smooth, bounded and uniformly continuous, and by Jensen's inequality (convexity in $p$) and the modulus $\omega$ of $H$ in $y$, $H(x, p + Dv^\varepsilon(x)) \le \overline{H}(p) + \theta/2 + \omega(\varepsilon)$. Choose $\varepsilon$ with $\omega(\varepsilon) < \theta/2$.

## Fidelity

Tran (2021), Theorem 5.18 (`thm: AP inf-sup formula`), `chapter-almostperiodic.tex`, statement lines 658–665, proof lines 669–717. The book reuses for its display an equation label of Chapter 4 (`sup-inf equation`); this does not change the statement. Differences: the book writes $\inf \sup$; the Lean states that $\overline{H}(p)$ is the greatest lower bound of the set of upper bounds $c$ of $y \mapsto H(y, p + D\varphi(y))$, which is the same and avoids junk values of $\sup$ for unbounded functions. The infimum need not be attained.

Vacuity check: the set is nonempty (the mollified correctors of the proof belong to it). $D\varphi$ is Mathlib's gradient, the true gradient since $\varphi$ is $C^1$. No integral or division appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (p : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    {c |
      ∃ φ,
        ContDiff ℝ 1 φ ∧
          Bornology.IsBounded (Set.range φ) ∧
            UniformContinuous φ ∧ ∀ (y : EuclideanSpace ℝ (Fin n)), H y (p + gradient φ y) ≤ c}
    (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
