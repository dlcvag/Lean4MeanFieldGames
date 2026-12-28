---
type: "definition"
title: "Inverse of the flux derivative"
summary: "The inverse function G = (F')⁻¹ of the derivative of a scalar flux F : ℝ → ℝ, defined via Function.invFun (deriv F)."
tags: ["pde", "hyperbolic", "conservation-laws"]
aliases: []
lean: ["PDEBase.Hyperbolic.fluxDerivInv"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

For a flux function $F : \mathbb{R} \to \mathbb{R}$, the **inverse flux derivative** $G : \mathbb{R} \to \mathbb{R}$ is a right-inverse choice function for $F'$, defined by selecting for each $y \in \mathbb{R}$ a preimage $z \in \mathbb{R}$ with $F'(z) = y$ whenever one exists (and an arbitrary default value otherwise).

## Why it matters

When $F \in C^2(\mathbb{R})$ is uniformly convex, $F'$ is strictly increasing and onto $\mathbb{R}$, so $G = (F')^{-1}$ is its unique global $C^1$ inverse ([[Flux-Derivative-Inverse-Spec]]). It gives the self-similar profile $G(x / t)$ inside the fan of [[Riemann-Problem-Rarefaction-Wave]].

## Fidelity

This formalizes $G := (F')^{-1}$ from Evans (2010), §3.4.2, equation (28), printed p. 144, and §3.4.4, printed p. 153. Because `fluxDerivInv F` is defined as `Function.invFun (deriv F)` without bundling convexity hypotheses into the definition, its inverse and regularity properties are established separately in [[Flux-Derivative-Inverse-Spec]] under $F \in C^2(\mathbb{R})$ and $F'' \ge \theta > 0$.

Vacuity check: `deriv F` and `Function.invFun` can return default values for arbitrary $F$, but whenever `fluxDerivInv` is used in [[Flux-Derivative-Inverse-Spec]] and [[Riemann-Problem-Rarefaction-Solution]], `ContDiff ℝ 2 F` and `∀ z, θ ≤ deriv (deriv F) z` (`θ > 0`) guarantee that `deriv F` is classical and bijective, so `fluxDerivInv F` is the unique genuine two-sided inverse.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.fluxDerivInv`, in `PDEBase.Spec.Hyperbolic.ConservationLaw`

```lean
PDEBase.Hyperbolic.fluxDerivInv (F : ℝ → ℝ) : ℝ → ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
