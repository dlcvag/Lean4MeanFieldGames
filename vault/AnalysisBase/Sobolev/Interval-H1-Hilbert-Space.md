---
type: "theorem"
title: "Hilbert space structure of H¹(I)"
summary: "For every open set I ⊆ ℝ, H¹(I) is a separable real Hilbert space with inner product ∫_I (u v + u' v') and norm √(‖u‖²_{L²} + ‖u'‖²_{L²}), canonically topologically isomorphic to W^{1,2}(I)."
tags: ["analysis", "sobolev", "functional-analysis", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Sobolev.Interval.h1Graph_isClosed", "AnalysisBase.Sobolev.Interval.h1_complete", "AnalysisBase.Sobolev.Interval.h1_separableSpace", "AnalysisBase.Sobolev.Interval.H1.norm_eq", "AnalysisBase.Sobolev.Interval.H1.inner_eq", "AnalysisBase.Sobolev.Interval.H1.value_equivW1p", "AnalysisBase.Sobolev.Interval.H1.weakDeriv_equivW1p"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalH1"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set, and define $H^1(I)$ as the weak-derivative graph inside the $\ell^2$-product Hilbert space $L^2(I) \times_2 L^2(I)$, equipped with its inherited real inner product and Hilbert norm. Then:
1. the graph defining $H^1(I)$ is closed in $L^2(I) \times_2 L^2(I)$, so $H^1(I)$ is a complete, separable real Hilbert space;
2. for all $u, v \in H^1(I)$, the function $x \mapsto u(x) v(x) + u'(x) v'(x)$ is Lebesgue integrable on $I$, the inner product satisfies
   $$
   \langle u, v \rangle_{H^1(I)} = \int_I \bigl(u(x) v(x) + u'(x) v'(x)\bigr)\,dx,
   $$
   and the norm satisfies
   $$
   \lVert u \rVert_{H^1(I)} = \sqrt{\lVert u \rVert_{L^2(I)}^2 + \lVert u' \rVert_{L^2(I)}^2};
   $$
3. $H^1(I)$ is canonically topologically linearly isomorphic to the [[Interval-Sobolev-Space|first-order Sobolev space]] $W^{1,2}(I)$ via a continuous linear equivalence preserving both function and weak-derivative classes.

## Why it matters

Equipping $H^1(I)$ with its Hilbert inner product enables Riesz representation, Lax–Milgram, and orthogonal projections for one-dimensional elliptic and parabolic PDEs on bounded and unbounded intervals.

## Proof idea

Transfer closedness of the weak-derivative graph from $L^2(I) \times_1 L^2(I)$ ([[Interval-Sobolev-Completeness]]) across the continuous linear equivalence `WithLp.prodContinuousLinearEquiv` between $L^2(I) \times_2 L^2(I)$ and $L^2(I) \times_1 L^2(I)$, giving `H1.equivW1p`, closedness of `h1Graph I`, completeness, and separability (from [[Interval-Sobolev-Separability]]). The inner-product and norm formulas follow directly from the `WithLp 2` product inner product and Mathlib's `L2.inner_def`.

## Fidelity

This formalizes the $H^1(I)$ definition and separable Hilbert space assertion of Brezis (2011), Section 8.2 and Proposition 8.1, printed p. 203. Because a Lean type carries at most one canonical `Norm` instance and the sum norm $\lVert u \rVert_{L^2} + \lVert u' \rVert_{L^2}$ on `W1p I 2` is not induced by an inner product, `H1 I` is realized as the corresponding closed submodule of `WithLp 2 (Lp ℝ 2 (volume.restrict I) × Lp ℝ 2 (volume.restrict I))` with the explicit continuous linear equivalence `H1.equivW1p I : H1 I ≃L[ℝ] W1p I 2`. The challenge `Challenges.AnalysisBase.Sobolev.IntervalH1` states the target independently. The definitions `H1Ambient`, `h1Graph`, `H1`, `H1.value`, `H1.weakDeriv` and `H1.equivW1p` are in `Spec/Sobolev/Interval` and are listed in the `lean` list of the definition note [[Interval-Sobolev-Space]], since a note with a challenge lists only the challenge's targets, so this note's `lean` list names only the theorems.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$). `H1.inner_eq` explicitly asserts `Integrable` for $u v + u' v'$ on $I$ alongside the integral formula, so the integral cannot default to zero. No `deriv` or division appears in the signatures.


The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalH1`

**Lean:** `AnalysisBase.Sobolev.Interval.h1Graph_isClosed`, in `AnalysisBase.Sobolev.IntervalBanach`

```lean
AnalysisBase.Sobolev.Interval.h1Graph_isClosed (I : TopologicalSpace.Opens ℝ) :
  IsClosed ↑(AnalysisBase.Sobolev.Interval.h1Graph I)
```

**Proof record:** [[Interval-H1-Hilbert-Space.proof]]

## Lean dependencies

- [[Interval-Sobolev-Space]]
<!-- generated:end -->
