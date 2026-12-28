---
type: "definition"
title: "Approximate differentiability at a point"
summary: "A function $f : \\mathbb{R}^n \\to \\mathbb{R}^m$ is approximately differentiable at $x$ if it admits an approximate Fréchet derivative $L : \\mathbb{R}^n \\to \\mathbb{R}^m$ at $x$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.ApproxDifferentiableAt", "AnalysisBase.Lp.HasApproxFDerivAt.approxDifferentiableAt"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $f : \mathbb{R}^n \to \mathbb{R}^m$, and let $x \in \mathbb{R}^n$. Then $f$ is **approximately differentiable at $x$** if there exists a continuous linear map $L : \mathbb{R}^n \to \mathbb{R}^m$ that is an [[Has-Approx-FDeriv-At|approximate Fréchet derivative]] of $f$ at $x$.

## Why it matters

Captures the existence of an approximate linear expansion of $f$ at $x$, which by uniqueness determines the approximate derivative canonically.

## Proof idea

Direct existential wrapper around `HasApproxFDerivAt f L x`.

## Fidelity

This is Evans and Gariepy (2015), Definition 6.1, printed p. 262. Since $\mathbb{R}^n$ is finite-dimensional, continuous linear maps `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` coincide with all $\mathbb{R}$-linear maps.

Vacuity check: satisfied by every classically differentiable function (in particular constant and linear maps).

## References

- [@evansgariepy2015, Definition 6.1, p. 262] exact: the book asks for a linear map `L` with approximate limit of the difference quotient equal to 0; Lean asks for a continuous linear map satisfying `HasApproxFDerivAt`, which is the same in finite dimension. Anchor: "approximately differentiable at".

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.ApproxDifferentiableAt`, in `AnalysisBase.Spec.Lp.Approximate`

```lean
AnalysisBase.Lp.ApproxDifferentiableAt {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
