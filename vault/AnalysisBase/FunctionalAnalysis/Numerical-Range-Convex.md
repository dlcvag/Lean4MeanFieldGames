---
type: "theorem"
title: "Convexity of the numerical range (Toeplitz–Hausdorff theorem)"
summary: "For every bounded linear operator T on a complex inner product space H, the numerical range W(T) = {⟨u, T u⟩ : ‖u‖ = 1} is a convex subset of ℂ."
tags: ["analysis", "functional-analysis", "hilbert-space", "spectral-theory", "complex"]
aliases: ["Toeplitz–Hausdorff theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.convex_numericalRange"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.NumericalRangeConvex"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a complex inner product space and let $T : H \to H$ be a continuous complex-linear operator. Then the [[Numerical-Range|numerical range]]
$$
W(T) := \{\langle u, T u \rangle_{\mathbb{C}} : u \in H,\; \lVert u \rVert = 1\} \subseteq \mathbb{C}
$$
is convex over $\mathbb{R}$.

## Why it matters

The Toeplitz–Hausdorff theorem is a cornerstone of spectral and operator theory on complex Hilbert spaces: combined with the fact that the spectrum lies in the closure of the numerical range, convexity of $W(T)$ gives geometric localization of eigenvalues and resolvent bounds.

## Proof idea

Given two distinct points $z_0 = \langle u_0, T u_0 \rangle$ and $z_1 = \langle u_1, T u_1 \rangle$ in $W(T)$ and $t \in (0, 1)$, replace $T$ by the affine rescale $S = (T - z_0 I) / (z_1 - z_0)$ so that $\langle u_0, S u_0 \rangle = 0$ and $\langle u_1, S u_1 \rangle = 1$. In particular $u_0$ and $u_1$ are linearly independent. Choose a unit phase $\omega \in \mathbb{C}$ ($\lvert \omega \rvert = 1$) so that the cross term $\langle \omega u_0, S u_1 \rangle + \langle u_1, S(\omega u_0) \rangle$ is real. Along the continuous curve of unit vectors $w(s) = ((1 - s) \omega u_0 + s u_1) / \lVert (1 - s) \omega u_0 + s u_1 \rVert$ for $s \in [0, 1]$, the value $\langle w(s), S w(s) \rangle$ stays real, equals $0$ at $s = 0$, and equals $1$ at $s = 1$; by the intermediate value theorem it hits $t$, giving $(1 - t) z_0 + t z_1 \in W(T)$.

## Fidelity

This formalizes the final convexity clause of Brezis (2011), Section 11.4, Proposition 11.33, printed p. 368. Brezis states the result for a complex Hilbert space $H$; Lean does not require completeness of $H$. The numerical range `numericalRange T` is defined in `lean/AnalysisBase/FunctionalAnalysis/NumericalRange.lean` using Mathlib's conjugate-linear-in-first-slot inner product `⟪u, T u⟫_ℂ`, matching Brezis's $(T u, u)$ (linear in the first slot).

Vacuity check: the hypothesis is satisfiable (e.g., $H = \mathbb{C}$, $T = \mathrm{id}$). No derivatives, integrals, or divisions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.NumericalRangeConvex`

**Lean:** `AnalysisBase.FunctionalAnalysis.convex_numericalRange`, in `AnalysisBase.FunctionalAnalysis.NumericalRangeConvex`

```lean
AnalysisBase.FunctionalAnalysis.convex_numericalRange.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
  Convex ℝ (AnalysisBase.FunctionalAnalysis.numericalRange T)
```

**Proof record:** [[Numerical-Range-Convex.proof]]

## Lean dependencies

- [[Numerical-Range]]
<!-- generated:end -->
