---
type: "theorem"
title: "Substitution along a C¹ lift of a circle map"
summary: "For a C¹ map X with X(a+1)=X(a)+1 and a continuous 1-periodic φ, the integral of φ(X(a))X'(a) over [0,1] equals the integral of φ over [0,1]."
tags: ["analysis", "calculus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.integral_comp_lift_mul_deriv"]
challenge: "Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $X:\mathbb R\to\mathbb R$ be of class $C^1$ with $X(a+1)=X(a)+1$ for all $a$, and let
$\varphi:\mathbb R\to\mathbb R$ be continuous and $1$-periodic, $\varphi(x+1)=\varphi(x)$. Then
$$
\int_0^1\varphi(X(a))\,X'(a)\,da=\int_0^1\varphi(x)\,dx .
$$
No monotonicity of $X$ is assumed: the lift condition alone suffices.

## Why it matters

A map $X$ with $X(a+1)=X(a)+1$ is a lift of a circle map of degree one, for instance the lift of a
diffeomorphism of the circle, as in a change of Lagrangian or mass coordinates on the circle.
The identity says that the pushforward of a periodic integrand along the lift does not change its
integral over a period.

## Proof idea

Substitution $x=X(a)$ gives $\int_0^1\varphi(X(a))X'(a)\,da=\int_{X(0)}^{X(1)}\varphi$, by Mathlib's
`intervalIntegral.integral_comp_mul_deriv`, which needs no monotonicity. Since $X(1)=X(0)+1$ and
$\varphi$ has period $1$, the integral of $\varphi$ over any interval of length $1$ is the integral
over $[0,1]$.

## Fidelity

No printed source in the project's bibliography states this; it is a project lemma, a direct
consequence of the change of variables formula and periodicity. The Lean hypotheses are as displayed:
`ContDiff ℝ 1 X` for the lift, `hX_lift` for $X(a+1)=X(a)+1$, `Continuous φ` and
`Function.Periodic φ 1`.

In Lean the derivative is `deriv X` and the integrals are interval integrals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger`

**Lean:** `AnalysisBase.Sobolev.integral_comp_lift_mul_deriv`, in `AnalysisBase.Sobolev.PeriodicC1Wirtinger`

```lean
AnalysisBase.Sobolev.integral_comp_lift_mul_deriv {X φ : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
  (hX_lift : ∀ (a : ℝ), X (a + 1) = X a + 1) (hφ : Continuous φ) (hφ_per : Function.Periodic φ 1) :
  ∫ (a : ℝ) in 0..1, φ (X a) * deriv X a = ∫ (x : ℝ) in 0..1, φ x
```

**Proof record:** [[Lift-Substitution-Circle-Map.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
