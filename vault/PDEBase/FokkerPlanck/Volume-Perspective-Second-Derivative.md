---
type: "theorem"
title: "Second derivative of the volume perspective"
summary: "For a C^2 energy density U on (0, infinity), the second derivative of s U(1/s) at s > 0 is s^-3 U''(1/s)."
tags: ["pde", "fokker-planck", "mass-coordinates", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.deriv2_volumePerspective"]
challenge: "Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $U:\mathbb R\to\mathbb R$ be of class $C^2$ on the open set $(0,\infty)$ and $s>0$. For the volume perspective $V_0(s)=s\,U(1/s)$,
$$V_0''(s)=s^{-3}\,U''\!\left(\frac1s\right).$$

## Why it matters

It shows that $V_0$ is convex on $(0,\infty)$ exactly when $U$ is, which is what makes the energy $\tau\mapsto\int_0^1V_0(X_\tau')$ convex along linear interpolation ([[Volume-Perspective-Geodesic-Convexity]]).

## Proof idea

On $(0,\infty)$, $V_0'(u)=U(1/u)-U'(1/u)/u$ by the product and chain rules; differentiating once more, the terms with $U'$ cancel and $V_0''(s)=U''(1/s)/s^3$.

## Fidelity

No printed source states it under this form: this is a project lemma, the standard formula for the second derivative of a perspective. Since $U$ is $C^2$ on the open set $(0,\infty)$, all derivatives are genuine, and $1/s$ lies in $(0,\infty)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

**Lean:** `PDEBase.FokkerPlanck.deriv2_volumePerspective`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

```lean
PDEBase.FokkerPlanck.deriv2_volumePerspective {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Set.Ioi 0))
  {s : ℝ} (hs : 0 < s) : deriv (deriv fun s => s * U (1 / s)) s = s ^ (-3) * deriv (deriv U) (1 / s)
```

**Proof record:** [[Volume-Perspective-Second-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
