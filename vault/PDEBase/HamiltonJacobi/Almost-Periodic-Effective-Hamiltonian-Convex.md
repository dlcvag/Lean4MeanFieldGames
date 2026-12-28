---
type: "theorem"
title: "The almost periodic effective Hamiltonian is convex when H is convex in p"
summary: "If H satisfies the standing assumptions of Chapter 5 and p -> H(y, p) is convex for every y, then Hbar is convex."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-20"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], with $p \mapsto H(y, p)$ convex for every $y \in \mathbb{R}^n$. Then the [[Almost-Periodic-Effective-Hamiltonian]] $\overline{H}$ is convex on $\mathbb{R}^n$.

## Why it matters

As in the periodic case ([[Effective-Hamiltonian-Convex]]), convexity passes from $H$ to $\overline{H}$, so the effective equation is again convex and has a Hopf–Lax formula.

## Proof idea

By [[Almost-Periodic-Effective-Hamiltonian-AE-Formula]]: if $v_1, v_2$ are bounded Lipschitz with $H(y, p_i + Dv_i) \le c_i$ almost everywhere, then for $\mu \in [0, 1]$ the function $\mu v_1 + (1 - \mu) v_2$ is bounded Lipschitz and, by convexity of $H(y, \cdot)$, satisfies $H(y, \mu p_1 + (1 - \mu) p_2 + D(\mu v_1 + (1 - \mu) v_2)) \le \mu c_1 + (1 - \mu) c_2$ almost everywhere. Take the infima.

## Fidelity

Tran (2021), Theorem 5.20 (`thm: AP H bar convex`), `chapter-almostperiodic.tex`, lines 733–737. The book derives it from Corollary 5.19 in one line. Convexity is Mathlib's convexity on all of $\mathbb{R}^n$.

Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$) and the conclusion is about the genuine effective Hamiltonian. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y)) :
  ConvexOn ℝ Set.univ (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Convex.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
