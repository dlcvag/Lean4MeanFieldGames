---
type: "theorem"
title: "Positive cell mass gives a uniform lower bound for periodic stationary Fokker–Planck solutions"
summary: "For ε > 0, a nonnegative, Z^d-periodic C2 solution of ε Δm - div(m b) = 0 with C1 drift whose integral over the unit cell is positive, for example a probability density, is bounded below by a positive constant."
tags: ["pde", "fokker-planck", "maximum-principle", "torus"]
aliases: []
lean: ["PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos"]
challenge: "Challenges.PDEBase.FokkerPlanck.StationaryPositivity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $\varepsilon > 0$. Let $m \in C^2(\mathbb{R}^d)$ be nonnegative and $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), let $b \in C^1(\mathbb{R}^d; \mathbb{R}^d)$, and suppose $\varepsilon \Delta m - \operatorname{div}(m b) = 0$ on $\mathbb{R}^d$ with classical coordinate derivatives. If $\int_{Q} m\,dx > 0$, where $Q$ is the unit cell $(0, 1]^d$ of [[Torus-Measure]], then there is $\delta > 0$ with $\delta \le m(x)$ for every $x \in \mathbb{R}^d$.

## Why it matters

A stationary Fokker–Planck solution normalized as a probability density on the torus, $\int_{\mathbb{T}^d} m = 1$, satisfies the hypothesis, so it is bounded away from zero.

## Proof idea

A positive integral forces $m(x_0) \ne 0$ for some $x_0$ (otherwise the integrand is $0$). Then apply [[Stationary-Fokker-Planck-Periodic-Lower-Bound]].

## Fidelity

1. Source: Evans, *Partial Differential Equations*, 2nd ed., §6.4.2, Theorem 4 (printed p. 350), with compactness of the torus; a corollary written for this library (proposal `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md`).
2. Differences from the source: positivity of the cell integral replaces the usual normalization $\int_{\mathbb{T}^d} m = 1$; only $m$ is periodic.
3. Vacuity check: $m$ is continuous and $Q$ is bounded, so $m$ is integrable on $Q$ and the integral is not Lean's junk value $0$; the hypothesis $0 < \int_Q m$ is genuinely satisfiable (for $m = 1$, $b = 0$, the integral is $1$). The derivatives are genuine because $m \in C^2$ and $b \in C^1$. No division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.StationaryPositivity`

**Lean:** `PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos`, in `PDEBase.FokkerPlanck.StationaryPositivity`

```lean
PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos {d : ℕ}
  {ε : ℝ} (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin d) → ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hm : ContDiff ℝ 2 m)
  (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
  (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ε * ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x -
          ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b y).ofLp i * m y) x =
        0)
  (hint : 0 < ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x) :
  ∃ δ, 0 < δ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)), δ ≤ m x
```

**Proof record:** [[Stationary-Fokker-Planck-Periodic-Integral-Positivity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
