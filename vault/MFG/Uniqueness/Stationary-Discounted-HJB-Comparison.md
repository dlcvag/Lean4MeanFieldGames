---
type: "theorem"
title: "Comparison principle for stationary discounted HJB equations"
summary: "For positive discount rate and nonnegative viscosity, a periodic C2 subsolution lies pointwise below a periodic C2 supersolution."
tags: ["mfg", "uniqueness", "hjb", "comparison", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_discounted_hjb_comparison"]
challenge: "Challenges.MFG.Uniqueness.StationaryValue"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\gamma, \nu \in \mathbb{R}$ with $\gamma > 0$ and $\nu \ge 0$, let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $u_1, u_2 : \mathbb{R}^d \to \mathbb{R}$ be [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] functions with $u_1, u_2 \in C^2(\mathbb{R}^d)$. Assume that for every $x \in \mathbb{R}^d$,
$$
\gamma u_1(x) - \nu \Delta u_1(x) + H(x, D u_1(x))
\le \gamma u_2(x) - \nu \Delta u_2(x) + H(x, D u_2(x)),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]]. Then $u_1(x) \le u_2(x)$ for every $x \in \mathbb{R}^d$.

## Why it matters

It immediately yields [[Stationary-Discounted-HJB-Unique]] and shows that classical comparison for discounted HJB equations requires no regularity or convexity assumptions on the Hamiltonian $H$.

## Proof idea

Apply [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]] to $w = u_1 - u_2$ to obtain a global maximum point $x_0$ with $D u_1(x_0) = D u_2(x_0)$ and $\Delta u_1(x_0) - \Delta u_2(x_0) \le 0$. Substituting into the differential inequality at $x_0$ cancels $H(x_0, D u_1(x_0)) = H(x_0, D u_2(x_0))$ and, using $\nu \ge 0$, yields $\gamma(u_1(x_0) - u_2(x_0)) \le 0$; dividing by $\gamma > 0$ gives $w(x) \le w(x_0) \le 0$ everywhere.

## Fidelity

Project lemma: no source prints this statement. Evans (2010), §10.4, Problems 10–11, printed pp. 605–606, concern the infinite-horizon discounted value function of a deterministic control problem on $\mathbb{R}^n$ (boundedness and regularity, and that it is a viscosity solution of the first-order equation), and do not state a comparison principle. This note proves a restricted classical case by an elementary maximum-principle argument: periodic $C^2$ sub- and supersolutions, with viscosity $\nu \ge 0$ and an arbitrary Hamiltonian $H$ that is not assumed to be a control Hamiltonian. It does not cover viscosity solutions, non-periodic solutions or the value function of Evans's exercises, and Evans is context only.

Vacuity check: `ContDiff ℝ 2` on $u_1, u_2$ makes all spatial gradients and Laplacians genuine; no integrals or divisions appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $\gamma = 1$, $\nu = 0$, $H = 0$). Its challenge is `Challenges.MFG.Uniqueness.StationaryValue`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryValue`

**Lean:** `MFG.Uniqueness.stationary_discounted_hjb_comparison`, in `MFG.Uniqueness.StationaryValue`

```lean
MFG.Uniqueness.stationary_discounted_hjb_comparison {d : ℕ} {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂) (hu₁_reg : ContDiff ℝ 2 u₁)
  (hu₂_reg : ContDiff ℝ 2 u₂)
  (hsub :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₁ x - ν * MFG.Uniqueness.spatialLaplacian u₁ x + H x (MFG.Uniqueness.spatialGrad u₁ x) ≤
        γ * u₂ x - ν * MFG.Uniqueness.spatialLaplacian u₂ x + H x (MFG.Uniqueness.spatialGrad u₂ x))
  (x : EuclideanSpace ℝ (Fin d)) : u₁ x ≤ u₂ x
```

**Proof record:** [[Stationary-Discounted-HJB-Comparison.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
