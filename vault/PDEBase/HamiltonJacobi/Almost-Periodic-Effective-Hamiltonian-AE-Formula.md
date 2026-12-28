---
type: "theorem"
title: "The almost periodic effective Hamiltonian as an infimum over almost-everywhere subsolutions, convex case"
summary: "If H satisfies the standing assumptions of Chapter 5 and is convex in p, then Hbar(p) is the infimum of the c for which some bounded Lipschitz v has H(y, p + Dv(y)) <= c for almost every y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-19"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], with $p \mapsto H(y, p)$ convex for every $y$, and let $\overline{H}$ be the [[Almost-Periodic-Effective-Hamiltonian]]. For $p \in \mathbb{R}^n$, $\overline{H}(p)$ is the greatest lower bound of the set of $c \in \mathbb{R}$ for which there is a bounded Lipschitz $v : \mathbb{R}^n \to \mathbb{R}$ with $H(y, p + Dv(y)) \le c$ for almost every $y \in \mathbb{R}^n$.

## Why it matters

The almost-everywhere formulation is stable under convex combinations of $(p, v)$, which is how convexity of $\overline{H}$ is proved ([[Almost-Periodic-Effective-Hamiltonian-Convex]]).

## Proof idea

The approximate correctors of [[Almost-Periodic-Cell-Constant]] are Lipschitz and satisfy the inequality at level $\overline{H}(p) + \delta$ almost everywhere, by Rademacher's theorem. Conversely, mollifying $v$ as in the proof of [[Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup]] turns an almost-everywhere subsolution at level $c$ into a $C^1$ bounded uniformly continuous function at level $c + \omega(\varepsilon)$, so $\overline{H}(p) \le c$ by that theorem.

## Fidelity

Tran (2021), Corollary 5.19 (`coro: formula AP H bar a.e.`), `chapter-almostperiodic.tex`, lines 720–728. As in Theorem 5.18 the book reuses an equation label of Chapter 4 for the display (`a.e representation`). Differences: the book's class $\mathrm{Lip}(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)$ is "bounded and Lipschitz", since Lipschitz functions are uniformly continuous; the book's $\inf$ is a greatest lower bound in the Lean.

Vacuity check: the set is nonempty. $Dv$ is Mathlib's gradient; a Lipschitz function is differentiable almost everywhere, and where it is not, the gradient's junk value $0$ is on a null set that "almost every" ignores. No integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (p : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    {c |
      ∃ v,
        (∃ K, LipschitzWith K v) ∧
          Bornology.IsBounded (Set.range v) ∧
            ∀ᵐ (y : EuclideanSpace ℝ (Fin n)), H y (p + gradient v y) ≤ c}
    (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-AE-Formula.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
