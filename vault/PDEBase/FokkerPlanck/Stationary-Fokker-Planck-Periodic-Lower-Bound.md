---
type: "theorem"
title: "Uniform positive lower bound for periodic stationary Fokker–Planck solutions"
summary: "For ε > 0, a nonnegative, Z^d-periodic C2 solution of ε Δm - div(m b) = 0 with C1 drift that is not identically zero is bounded below by a positive constant."
tags: ["pde", "fokker-planck", "maximum-principle", "torus"]
aliases: []
lean: ["PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_viscosity"]
challenge: "Challenges.PDEBase.FokkerPlanck.StationaryPositivity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $\varepsilon > 0$. Let $m \in C^2(\mathbb{R}^d)$ be nonnegative and $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), let $b \in C^1(\mathbb{R}^d; \mathbb{R}^d)$, and suppose $\varepsilon \Delta m - \operatorname{div}(m b) = 0$ at every point of $\mathbb{R}^d$, written with classical coordinate derivatives as in [[Stationary-Fokker-Planck-Positivity-Viscosity]]. If $m(x_0) \ne 0$ for some $x_0$, then there is $\delta > 0$ with $\delta \le m(x)$ for every $x \in \mathbb{R}^d$.

## Why it matters

On the torus a nontrivial stationary density is bounded away from zero, so $\log m$ and $1/m$ are bounded. Stationary mean-field game estimates use this to work with $\log m$ and quotients by $m$.

## Proof idea

By [[Stationary-Fokker-Planck-Positivity-Viscosity]] and $m(x_0) \ne 0$, $m > 0$ everywhere. The continuous function $m$ attains a minimum $\delta > 0$ on the compact closed unit cell $[0, 1]^d$, and every $x$ is an integer translate of a point of that cell, so periodicity gives $m(x) \ge \delta$.

## Fidelity

1. Source: Evans, *Partial Differential Equations*, 2nd ed., §6.4.2, Theorem 4 (printed p. 350), with compactness of the torus. No source states this exact result; it is a corollary written for this library (proposal `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md`).
2. Differences from the source: the torus is modelled by periodic functions on $\mathbb{R}^d$ (`AnalysisBase.Domains.IsPeriodic`). Only $m$ is assumed periodic; periodicity of $b$ is not needed and not assumed. Periodicity of $m$ is needed: $m(x) = e^{-\|x\|^2/2}$, $b(x) = -x$, $\varepsilon = 1$ solve the equation on $\mathbb{R}^d$ with $m > 0$ and $\inf m = 0$.
3. Vacuity check: the derivatives are genuine because $m \in C^2$ and $b \in C^1$; no integral or division appears. The hypotheses are satisfiable ($m = 1$, $b = 0$), and the conclusion is not implied by the hypotheses alone without the theorem (it fails for nonperiodic solutions, as above). $d = 0$ is allowed; then $\mathbb{R}^0$ is a point and the claim is immediate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.StationaryPositivity`

**Lean:** `PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_viscosity`, in `PDEBase.FokkerPlanck.StationaryPositivity`

```lean
PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_viscosity {d : ℕ} {ε : ℝ}
  (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin d) → ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hm : ContDiff ℝ 2 m)
  (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
  (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ε * ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x -
          ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b y).ofLp i * m y) x =
        0)
  (hm_ne : ∃ x₀, m x₀ ≠ 0) : ∃ δ, 0 < δ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)), δ ≤ m x
```

**Proof record:** [[Stationary-Fokker-Planck-Periodic-Lower-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
