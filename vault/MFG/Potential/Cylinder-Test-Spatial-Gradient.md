---
type: "definition"
title: "Spatial gradient of a periodic cylinder test"
summary: "For a periodic C¹ cylinder test φ, the vector of its classical spatial partial derivatives at a point of the cylinder ℝ × 𝕋^d."
tags: ["mfg", "potential", "calculus"]
aliases: []
lean: ["MFG.Potential.c1SpaceGrad"]
sources: ["GPV"]
authored_by: ["claude"]
---

## Statement

Let $d \ge 0$ be an integer and let $\varphi$ be a [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] on $\mathbb{R} \times \mathbb{R}^d$. For a point $z = (t, x)$ of the cylinder $\mathbb{R} \times \mathbb{T}^d$, the **spatial gradient** of $\varphi$ at $z$ is the vector
$$
\nabla_x \varphi(z) := \bigl( \partial_{x_1} \varphi(z), \ldots, \partial_{x_d} \varphi(z) \bigr) \in \mathbb{R}^d,
$$
whose $i$th entry is the $i$th spatial derivative of the test, $D\varphi(t, \bar{x})(0, e_i)$, evaluated at the representative $\bar{x} \in (0, 1]^d$ of $x$.

## Why it matters

The gradient of a test potential enters the Hamilton–Jacobi inequality and the weak continuity equation in the variational formulation of time-dependent potential mean-field games ([[Classical-Cylinder-Potential-MFG-Weak-Duality]]).

## Proof idea

This is a definition.

## Fidelity

Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §1.2.4, use the spatial gradient $D_x \varphi$ of a test function on the torus. The Lean definition collects the coordinate derivatives of the test into a vector of $\mathbb{R}^d$ with its Euclidean structure. The definition was moved unchanged from `MFG.Potential.ClassicalOptimality` to `MFG.Spec.Potential.Basic` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Potential.c1SpaceGrad`, in `MFG.Spec.Potential.Basic`

```lean
MFG.Potential.c1SpaceGrad {d : ℕ} (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (z : ℝ × UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d)
```

## Lean dependencies

- [[Cylinder-Test-Function]]
<!-- generated:end -->
