---
type: "definition"
title: "Gradient and Laplacian of a smooth periodic test on the torus"
summary: "For a smooth periodic test φ, the vector of its classical partial derivatives and its classical Laplacian, evaluated at a point of the torus."
tags: ["mfg", "potential", "calculus"]
aliases: []
lean: ["MFG.Potential.smoothTorusGrad", "MFG.Potential.smoothTorusLaplacian"]
sources: ["GPV"]
authored_by: ["claude"]
---

## Statement

Let $d \ge 0$ be an integer and let $\varphi$ be a [[Smooth-Periodic-Function|smooth periodic function]] on $\mathbb{R}^d$. For $x \in \mathbb{T}^d$, let $\bar{x} \in (0, 1]^d$ be its representative. The **gradient** and the **Laplacian** of $\varphi$ at $x$ are
$$
\nabla \varphi(x) := \bigl( \partial_1 \varphi(\bar{x}), \ldots, \partial_d \varphi(\bar{x}) \bigr) \in \mathbb{R}^d, \qquad \Delta \varphi(x) := \sum_{i=1}^d \partial_i \partial_i \varphi(\bar{x}),
$$
where $\partial_i$ is the classical partial derivative in the $i$th coordinate direction.

## Why it matters

These enter the stationary variational characterization of potential mean-field games on the torus ([[Stationary-Torus-Potential-MFG-Saddle-Point-Optimality]]).

## Proof idea

This is a definition.

## Fidelity

Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §1.2.4 and §4.3.2, use the gradient and Laplacian of test functions on the torus. Because $\varphi$ is smooth and periodic, the values do not depend on the representative chosen. The definitions were moved unchanged from `MFG.Potential.ClassicalOptimality` to `MFG.Spec.Potential.Basic` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Potential.smoothTorusGrad`, in `MFG.Spec.Potential.Basic`

```lean
MFG.Potential.smoothTorusGrad {d : ℕ} (φ : AnalysisBase.Domains.SmoothPeriodic d)
  (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d)
```

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
