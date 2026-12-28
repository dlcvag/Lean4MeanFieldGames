---
type: "theorem"
title: "Infinite-Dimensional Separable Hilbert Spaces Are Isometric to $L^2(0, 1)$"
summary: "Every infinite-dimensional separable Hilbert space over ℝ or ℂ is isometrically isomorphic to L²((0, 1); 𝕜)."
tags: ["functional-analysis", "hilbert-space", "separable-space", "l2-space"]
aliases: ["Separable-Hilbert-Isometric-L2-Ioo", "Friedman Corollary 6.4.9"]
lean: ["AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_L2_Ioo"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be an infinite-dimensional separable Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Then there exists a $\mathbb{K}$-linear isometric isomorphism between $H$ and $L^2((0, 1); \mathbb{K})$ equipped with Lebesgue measure restricted to the open unit interval $(0, 1)$.

## Why it matters

This classification theorem identifies every infinite-dimensional separable Hilbert space with the concrete function space $L^2(0, 1)$, showing that all such spaces share the same linear-isometric structure.

## Proof idea

Any infinite-dimensional separable Hilbert space admits a countable infinite Hilbert basis indexed by $\mathbb{N}$. The space $L^2((0, 1); \mathbb{K})$ is separable and infinite-dimensional (as witnessed by the pairwise orthogonal indicators of the disjoint intervals $(1/(n+2), 1/(n+1)) \subseteq (0, 1)$), so it also admits a Hilbert basis indexed by $\mathbb{N}$. Composing the coordinate isometries to $\ell^2(\mathbb{N}; \mathbb{K})$ gives a linear isometric equivalence $H \simeq_{\mathrm{li}} L^2((0, 1); \mathbb{K})$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.4, Corollary 6.4.9, printed p. 216.
- **Differences:** Friedman states the result over $\mathbb{C}$ (noting extension to $\mathbb{R}$ in Definition 6.1.1, p. 201); the Lean theorem covers both via `[RCLike 𝕜]`. Infinite-dimensionality is expressed as `¬ FiniteDimensional 𝕜 H`, and $L^2(0, 1)$ is Mathlib's `MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))`. The conclusion is `Nonempty (H ≃ₗᵢ[𝕜] ...)`, and by polarization every linear isometric equivalence preserves the inner product.
- **Vacuity check:** The hypotheses (`SeparableSpace H` and `¬ FiniteDimensional 𝕜 H`) are satisfied by standard spaces such as $\ell^2(\mathbb{N})$ and $L^2(0, 1)$; the conclusion is non-vacuous and universe-polymorphic in `𝕜` and `H`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert`

**Lean:** `AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_L2_Ioo`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

```lean
AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_L2_Ioo.{u_1, u_2} {𝕜 : Type u_1}
  [RCLike 𝕜] {H : Type u_2} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (hH : ¬FiniteDimensional 𝕜 H) :
  Nonempty (H ≃ₗᵢ[𝕜] ↥(MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))))
```

**Proof record:** [[Separable-Hilbert-Isometric-L2-Ioo.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
