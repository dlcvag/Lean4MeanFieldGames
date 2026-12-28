---
type: "definition"
title: "Resolvent of a monotone linear operator"
summary: "For $\\lambda > 0$, the resolvent $J_\\lambda = (I + \\lambda A)^{-1} \\in \\mathcal{L}(H)$ is the continuous linear two-sided inverse of $I + \\lambda A$ whenever it exists (and $0$ otherwise)."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Monotone.monotoneResolvent"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real inner product space, let $A : D(A) \subseteq H \to H$ be a partially defined linear operator on $H$, and let $\lambda \in \mathbb{R}$. Whenever $\lambda > 0$ and there exists a continuous linear operator $J : H \to H$ that is a two-sided inverse of $I + \lambda A : D(A) \to H$ (meaning $J(u + \lambda A u) = u$ for all $u \in D(A)$, and for every $f \in H$ there exists $u \in D(A)$ with $J f = u$ and $u + \lambda A u = f$), the **resolvent** $J_\lambda$ of $A$ at $\lambda$ is that uniquely determined operator $J \in \mathcal{L}(H)$; otherwise $J_\lambda = 0$.

## Why it matters

The resolvent $J_\lambda = (I + \lambda A)^{-1}$ is a bounded contraction on $H$ for every $\lambda > 0$ when $A$ is maximal monotone, and is the building block of the Yosida approximation and the Hille–Yosida theorem.

## Proof idea

Defined classically by choosing the bounded linear two-sided inverse whenever $\lambda > 0$ and one exists, and returning $0$ outside that regime (mirroring `LinearPMap.adjoint` in Mathlib so limits as $\lambda \to 0^+$ can be taken on $\mathbb{R}$ without proof arguments in the type).

## Fidelity

This is Brezis (2011), Section 7.1, Definition, printed p. 182. Named `monotoneResolvent` to avoid colliding with Mathlib's spectral `_root_.resolvent`. Whenever the existence condition holds, the two-sided inverse is unique, and `dense_isClosed_and_resolvent` proves that it exists for every $\lambda > 0$ when $H$ is complete and $A$ is maximal monotone.

Vacuity check: all theorems using `monotoneResolvent` assume `0 < lam` (or filter along `𝓝[>] (0 : ℝ)`) and maximal monotonicity, where the non-junk branch is always taken.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.monotoneResolvent`, in `AnalysisBase.Spec.Monotone.Linear`

```lean
AnalysisBase.Monotone.monotoneResolvent.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) (lam : ℝ) : H →L[ℝ] H
```

## Lean dependencies

None with notes.
<!-- generated:end -->
