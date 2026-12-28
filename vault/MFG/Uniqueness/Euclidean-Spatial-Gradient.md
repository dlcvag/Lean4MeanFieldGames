---
type: "definition"
title: "Euclidean spatial gradient"
summary: "Vector of coordinate partial derivatives of a real-valued function on Euclidean space."
tags: ["mfg", "uniqueness", "calculus"]
aliases: []
lean: ["MFG.Uniqueness.spatialGrad"]
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number and let $u : \mathbb{R}^d \to \mathbb{R}$, where $\mathbb{R}^d$ carries its Euclidean structure. The spatial gradient of $u$ at $x \in \mathbb{R}^d$ is the vector $D u(x) \in \mathbb{R}^d$ whose $i$-th coordinate is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]] $\partial_i u(x)$ for each $i \in \{1, \dots, d\}$.

## Why it matters

It supplies the classical momentum argument $D u(x) \in \mathbb{R}^d$ evaluated inside the Hamiltonian $H(x, D u(x))$ and drift $D_p H(x, D u(x))$ in both stationary and time-dependent mean-field game systems.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Source: standard Euclidean gradient used in Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.1, printed p. 9, and Chapter 3, §3.1, printed p. 19.

In Lean, `spatialGrad u x` wraps the tuple `fun i => partialDeriv i u x` into `EuclideanSpace ℝ (Fin d)` via `WithLp.toLp 2`. Because `partialDeriv` uses Mathlib's totalized `fderiv`, `spatialGrad u x` is meaningful when `u` is differentiable at `x` (all theorems in this chapter using `spatialGrad` assume `ContDiff ℝ 2` on `u`, except `stationary_weakFP_of_classical` which directly assumes `C¹` regularity of the composed drift `x ↦ DpH₀ x (spatialGrad u x) i`). This definition currently resides in `MFG.Uniqueness.StationaryDensity` rather than in `Spec/`, which blocks challenges for theorems that reference it.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Uniqueness.spatialGrad`, in `MFG.Spec.Uniqueness.Basic`

```lean
MFG.Uniqueness.spatialGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
  (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
