---
type: "theorem"
title: "Convexity of the squared k-th derivative energy along linear interpolation of lifts"
summary: "Along a linear interpolation of two C^k functions, the integral over [0,1] of the squared k-th derivative is a quadratic polynomial in the parameter with nonnegative leading coefficient."
tags: ["pde", "fokker-planck", "mass-coordinates", "convexity", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn"]
challenge: "Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $k\in\mathbb N$ and let $X_0,X_1:\mathbb R\to\mathbb R$ be of class $C^k$. For $\tau\in\mathbb R$ let $X_\tau=(1-\tau)X_0+\tau X_1$ and
$$E_k(\tau)=\int_0^1\bigl(\partial_a^kX_\tau(a)\bigr)^2\,da .$$
Then $E_k''(\tau)=2\int_0^1\bigl(\partial_a^kX_1-\partial_a^kX_0\bigr)^2\,da$ for every $\tau\in\mathbb R$ (the second derivative of $E_k$ as a function of $\tau$), and $E_k$ is convex on $\mathbb R$.

## Why it matters

These are the Sobolev-type energies of the specific volume and the Lagrangian velocity in mass coordinates; their convexity along the linear interpolation of lifts is used together with [[Volume-Perspective-Geodesic-Convexity]].

## Proof idea

$\partial_a^kX_\tau=(1-\tau)\partial_a^kX_0+\tau\partial_a^kX_1$, so $E_k(\tau)=A+B\tau+C\tau^2$ with $C=\int_0^1(\partial_a^kX_1-\partial_a^kX_0)^2\ge0$ and all integrands continuous.

## Fidelity

No printed source states it: this is a project lemma. All hypotheses are printed above. For $k=0$ the derivative $\partial_a^0$ is the function itself. The integrands are continuous, so the integrals are genuine Bochner integrals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

**Lean:** `PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

```lean
PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn {k : ℕ} {X₀ X₁ : ℝ → ℝ}
  (hX₀ : ContDiff ℝ (↑k) X₀) (hX₁ : ContDiff ℝ (↑k) X₁) :
  have Ek := fun τ => ∫ (a : ℝ) in 0..1, iteratedDeriv k (fun b => (1 - τ) * X₀ b + τ * X₁ b) a ^ 2;
  (∀ (τ : ℝ),
      deriv (deriv Ek) τ =
        2 * ∫ (a : ℝ) in 0..1, (iteratedDeriv k X₁ a - iteratedDeriv k X₀ a) ^ 2) ∧
    ConvexOn ℝ Set.univ Ek
```

**Proof record:** [[Geodesic-Derivative-Energy-Convexity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
