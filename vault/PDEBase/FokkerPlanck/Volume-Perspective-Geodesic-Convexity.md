---
type: "theorem"
title: "Convexity of the perspective energy along linear interpolation of lifts"
summary: "For a convex energy density U, the energy of the specific volume along the linear interpolation of two smooth increasing lifts is convex in the interpolation parameter, with an explicit second derivative."
tags: ["pde", "fokker-planck", "mass-coordinates", "convexity", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.volumePerspective_geodesic_convex"]
challenge: "Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $U:\mathbb R\to\mathbb R$ be $C^2$ on $(0,\infty)$ with $U''\ge0$ on $(0,\infty)$, and let $X_0,X_1:\mathbb R\to\mathbb R$ be of class $C^2$ with $X_0'>0$ and $X_1'>0$ everywhere. Let $V_0(s)=s\,U(1/s)$ be the volume perspective of $U$ and, for $\tau\in\mathbb R$,
$$E(\tau)=\int_0^1V_0\bigl((1-\tau)X_0'(a)+\tau X_1'(a)\bigr)\,da .$$
Then for every $\tau\in(0,1)$,
$$E''(\tau)=\int_0^1V_0''\bigl((1-\tau)X_0'(a)+\tau X_1'(a)\bigr)\,\bigl(X_1'(a)-X_0'(a)\bigr)^2\,da,$$
and $E$ is convex on $[0,1]$.

## Why it matters

By [[Perspective-Energy-Representation]], $E(\tau)=\int U(m_\tau)\,dx$ for the density $m_\tau$ whose lift is $X_\tau=(1-\tau)X_0+\tau X_1$, so this is displacement convexity of the density energy along the one-dimensional geodesic of lifts. By [[Volume-Perspective-Second-Derivative]], $V_0''\ge0$ on $(0,\infty)$.

## Proof idea

On $[0,1]$ the interpolated slope $s_\tau=(1-\tau)X_0'+\tau X_1'$ is positive, so $V_0(s_\tau)$ is $C^1$ jointly on an open set containing $[0,1]\times\mathbb R$ and one differentiates under the integral sign twice; the second derivative is nonnegative by [[Volume-Perspective-Second-Derivative]] and $U''\ge0$, and a function that is continuous on $[0,1]$ with nonnegative second derivative in the interior is convex.

## Fidelity

No printed source states it: this is a project lemma. All hypotheses are printed above. $V_0''$ is evaluated at $s_\tau(a)>0$ for $\tau\in[0,1]$, where $V_0$ is $C^2$, so no junk value occurs in the second-derivative identity, and $E$ is defined by Bochner integrals of continuous functions on $[0,1]$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

**Lean:** `PDEBase.FokkerPlanck.volumePerspective_geodesic_convex`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

```lean
PDEBase.FokkerPlanck.volumePerspective_geodesic_convex {U X₀ X₁ : ℝ → ℝ}
  (hU : ContDiffOn ℝ 2 U (Set.Ioi 0)) (hU_conv : ∀ s ∈ Set.Ioi 0, 0 ≤ deriv (deriv U) s)
  (hX₀ : ContDiff ℝ 2 X₀) (hX₁ : ContDiff ℝ 2 X₁) (hX₀_pos : ∀ (a : ℝ), 0 < deriv X₀ a)
  (hX₁_pos : ∀ (a : ℝ), 0 < deriv X₁ a) :
  have E := fun τ =>
    ∫ (a : ℝ) in 0..1, (fun s => s * U (1 / s)) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a);
  (∀ τ ∈ Set.Ioo 0 1,
      deriv (deriv E) τ =
        ∫ (a : ℝ) in 0..1,
          deriv (deriv fun s => s * U (1 / s)) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a) *
            (deriv X₁ a - deriv X₀ a) ^ 2) ∧
    ConvexOn ℝ (Set.Icc 0 1) E
```

**Proof record:** [[Volume-Perspective-Geodesic-Convexity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
