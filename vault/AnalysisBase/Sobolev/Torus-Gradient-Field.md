---
type: "definition"
title: "Euclidean gradient field of a torus Sobolev function"
summary: "The vector field on the torus whose coordinates are the chosen representatives of the weak partial derivatives of a W^{1,p} function, as a point of Euclidean space."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.gradientField"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number, $1 \le p \le \infty$, and $u \in W^{1,p}(\mathbb{T}^d)$, the [[Torus-Sobolev-Space]] on the torus with its normalized Haar measure ([[Torus-Measure]]). The gradient field of $u$ is the function $Du : \mathbb{T}^d \to \mathbb{R}^d$ with
$$
Du(x) = \bigl(\partial_1 u(x), \dots, \partial_d u(x)\bigr),
$$
where $\partial_i u$ is the fixed representative of the class of the $i$th weak derivative of $u$, and $\mathbb{R}^d$ carries the Euclidean norm. Two choices of representatives give gradient fields that agree almost everywhere.

## Why it matters

The coordinate derivatives of [[Torus-Sobolev-Space]] are separate classes; isotropic quantities such as $|Du|$, the Euclidean length of the gradient, need them assembled into one vector field. The [[Torus-Isotropic-Regularizer]] is built on it.

## Behaviour

`AnalysisBase.Sobolev.Torus.memLp_gradientField` shows that it is in $L^p(\mathbb{T}^d; \mathbb{R}^d)$, and `norm_gradient_le_gradientLp` compares each coordinate with the whole field. Both are in `AnalysisBase.Sobolev.Torus`.

## Fidelity

This is the usual weak gradient, written with the Euclidean norm on its values; no source is needed beyond the definition of [[Torus-Sobolev-Space]]. It is in `AnalysisBase.Spec.Sobolev.TorusGradientField`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Torus.gradientField`, in `AnalysisBase.Spec.Sobolev.TorusGradientField`

```lean
AnalysisBase.Sobolev.Torus.gradientField {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)
```

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
