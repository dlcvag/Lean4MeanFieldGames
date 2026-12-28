---
type: "theorem"
title: "Positivity dichotomy for the stationary Fokker–Planck equation on the whole space"
summary: "For ε > 0, a nonnegative C2 solution on all of ℝ^d of ε Δm - div(m b) = 0 with C1 drift b is either identically zero or strictly positive everywhere."
tags: ["pde", "fokker-planck", "maximum-principle"]
aliases: []
lean: ["PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero_viscosity"]
challenge: "Challenges.PDEBase.FokkerPlanck.StationaryPositivity"
sources: ["evansPartialDifferentialEquations2010", "GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $\varepsilon > 0$. Let $m \in C^2(\mathbb{R}^d)$ with $m \ge 0$ and $b \in C^1(\mathbb{R}^d; \mathbb{R}^d)$, and suppose
$$
\varepsilon \sum_{i=1}^d \partial_{x_i}\partial_{x_i} m(x) - \sum_{i=1}^d \partial_{x_i}\bigl(b_i\, m\bigr)(x) = 0 \quad \text{for every } x \in \mathbb{R}^d,
$$
with $\partial_{x_i}$ the classical coordinate derivative of [[Smooth-Periodic-Function]]. Then either $m(x) = 0$ for every $x$, or $m(x) > 0$ for every $x$.

## Why it matters

A stationary density of a diffusion $dX = b(X)\,dt + \sqrt{2\varepsilon}\,dW$ is either trivial or charges every open set with a positive density. This is the form used for stationary mean-field games with viscosity, where logarithms and quotients by $m$ need $m > 0$.

## Proof idea

Apply [[Stationary-Fokker-Planck-Supersolution-Positivity]] with $U = \mathbb{R}^d$, which is open and preconnected; an equation is in particular a supersolution.

## Fidelity

1. Source: Evans, *Partial Differential Equations*, 2nd ed., §6.4.2, Theorem 4 (printed p. 350). Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems*, Chapter 4, §4.1, Proposition 4.3 (printed p. 36) is the time-dependent statement (preservation of nonnegativity), not this one; the stationary strict positivity is a corollary written for this library (proposal `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md`).
2. Differences from the source: the equation is posed on all of $\mathbb{R}^d$ rather than on the torus; neither $m$ nor $b$ is assumed periodic, so torus solutions (periodic $m$ and $b$) are a special case. No integrability or normalization of $m$ is assumed.
3. Vacuity check: $m$ is $C^2$ and $b$ is $C^1$ on $\mathbb{R}^d$, so every `partialDeriv` in `hpde` is a genuine derivative. No integral or division appears. The hypotheses are satisfiable ($m = 1$, $b = 0$; or $m(x) = e^{-\|x\|^2/(2\varepsilon)}$, $b(x) = -x$), and both alternatives occur.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.StationaryPositivity`

**Lean:** `PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero_viscosity`, in `PDEBase.FokkerPlanck.StationaryPositivity`

```lean
PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero_viscosity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
  {m : EuclideanSpace ℝ (Fin d) → ℝ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiff ℝ 2 m) (hb : ContDiff ℝ 1 b)
  (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ε * ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x -
          ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b y).ofLp i * m y) x =
        0) :
  (∀ (x : EuclideanSpace ℝ (Fin d)), m x = 0) ∨ ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x
```

**Proof record:** [[Stationary-Fokker-Planck-Positivity-Viscosity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
