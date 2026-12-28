---
type: "definition"
title: "Numerical range of an operator"
summary: "The numerical range W(T) of a bounded operator T on a complex inner product space is the set of values ⟨u, T u⟩ over unit vectors u."
tags: ["analysis", "functional-analysis", "hilbert-space", "spectral-theory", "complex"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.numericalRange"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a complex inner product space and let $T : H \to H$ be a continuous complex-linear operator. The **numerical range** of $T$ is the set
$$
W(T) := \{ \langle u, T u \rangle : u \in H,\ \lVert u \rVert = 1 \} \subseteq \mathbb{C},
$$
where the inner product $\langle \cdot, \cdot \rangle$ is conjugate linear in its first argument and linear in its second.

## Why it matters

The numerical range localizes the spectrum: $\sigma(T)$ lies in the closure of $W(T)$, and the distance from a point to $W(T)$ bounds the norm of the resolvent. It is convex ([[Numerical-Range-Convex]]).

## Proof idea

This is a definition.

## Fidelity

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Section 11.4, Proposition 11.33, printed p. 367, where $W(T) = \{(Tu, u) ; u \in H,\ |u| = 1\}$.

Brezis's inner product is linear in its first argument, while Mathlib's is conjugate linear in its first argument. Brezis's $(Tu, u)$ is therefore Mathlib's $\langle u, T u \rangle$, which is what the Lean definition uses, so the set is the same as in the book. Brezis takes $H$ to be a complex Hilbert space; the definition does not need completeness. The definition was moved unchanged from `AnalysisBase.FunctionalAnalysis.NumericalRange` to `AnalysisBase.Spec.FunctionalAnalysis.NumericalRange` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.numericalRange`, in `AnalysisBase.Spec.FunctionalAnalysis.NumericalRange`

```lean
AnalysisBase.FunctionalAnalysis.numericalRange.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Set ℂ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
