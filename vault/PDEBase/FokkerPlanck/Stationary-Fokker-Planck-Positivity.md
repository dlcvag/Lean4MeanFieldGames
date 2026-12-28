---
type: "theorem"
title: "Positivity dichotomy for the stationary Fokker–Planck equation with unit viscosity"
summary: "A nonnegative C2 solution on all of ℝ^d of Δm - div(m b) = 0 with C1 drift b is either identically zero or strictly positive everywhere."
tags: ["pde", "fokker-planck", "maximum-principle"]
aliases: []
lean: ["PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero"]
challenge: "Challenges.PDEBase.FokkerPlanck.StationaryPositivity"
sources: ["evansPartialDifferentialEquations2010", "GilTru", "GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $m \in C^2(\mathbb{R}^d)$ with $m \ge 0$, and $b \in C^1(\mathbb{R}^d; \mathbb{R}^d)$, and suppose
$$
\sum_{i=1}^d \partial_{x_i}\partial_{x_i} m(x) - \sum_{i=1}^d \partial_{x_i}\bigl(b_i\, m\bigr)(x) = 0 \quad \text{for every } x \in \mathbb{R}^d,
$$
with $\partial_{x_i}$ the classical coordinate derivative of [[Smooth-Periodic-Function]]. Then either $m \equiv 0$ or $m(x) > 0$ for every $x$.

## Why it matters

This is the normalization $\varepsilon = 1$ used in the Fokker–Planck equations of Gomes–Pimentel–Voskanyan, where the operator is $\Delta m - \operatorname{div}(m b)$.

## Proof idea

The case $\varepsilon = 1$ of [[Stationary-Fokker-Planck-Positivity-Viscosity]].

## Fidelity

1. Source: Evans, *Partial Differential Equations*, 2nd ed., §6.4.2, Theorem 4 (printed p. 350); Gilbarg–Trudinger, Theorem 3.5; the time-dependent counterpart is Gomes–Pimentel–Voskanyan, Proposition 4.3 (printed p. 36). As for [[Stationary-Fokker-Planck-Positivity-Viscosity]], the stationary statement is a corollary written for this library.
2. Differences from the source: posed on $\mathbb{R}^d$ without periodicity, so torus solutions are a special case; no normalization of $m$.
3. Vacuity check: as in [[Stationary-Fokker-Planck-Positivity-Viscosity]]: the derivatives are genuine because $m \in C^2$ and $b \in C^1$; no integral or division; satisfiable by $m = 1$, $b = 0$ and by $m(x) = e^{-\|x\|^2/2}$, $b(x) = -x$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.StationaryPositivity`

**Lean:** `PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero`, in `PDEBase.FokkerPlanck.StationaryPositivity`

```lean
PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hm : ContDiff ℝ 2 m)
  (hb : ContDiff ℝ 1 b) (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x -
          ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b y).ofLp i * m y) x =
        0) :
  (∀ (x : EuclideanSpace ℝ (Fin d)), m x = 0) ∨ ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x
```

**Proof record:** [[Stationary-Fokker-Planck-Positivity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
