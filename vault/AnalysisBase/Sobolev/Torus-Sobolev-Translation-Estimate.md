---
type: "theorem"
title: "Translation estimate in the torus Sobolev space"
summary: "Translating a torus Sobolev function by h moves it in Lp by at most d|h| times the sum of its derivative norms."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusRellich"
task: "TORUS-SOBOLEV-TRANSLATION-ESTIMATE"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $1\le p<\infty$. Let $u$ belong to the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$, with value $u$ and weak derivatives $\partial_1u,\dots,\partial_du$ in $L^p(\mathbb T^d)$ for normalized Haar measure from [[Torus-Measure]]. For every $h\in\mathbb R^d$, let $u(\cdot+h)$ be the translate of $u$ by the class $q(h)$ of $h$ in $\mathbb T^d$. Then
$$
\|u(\cdot+h)-u\|_{L^p}\le d\,|h|_2\sum_{i=1}^d\|\partial_iu\|_{L^p}.
$$

## Why it matters

This is the uniform translation control that drives [[Torus-Rellich-Compactness]]. The constant is deliberately not optimal.

## Proof idea

For smooth periodic functions, write the difference as an integral of the derivative along the segment from $x$ to $x+h$, apply Jensen's inequality and invariance of Haar measure, and bound the directional derivative by $|h|_2$ times the sum of coordinate derivatives. Extend by density of smooth functions in the graph norm, since both sides are continuous in that norm.

## Fidelity

Periodic adaptation of the translation estimate used in Brezis, Theorem 9.16, printed p. 286, via Proposition 9.3, p. 267, and of Evans, §5.7, proof of Theorem 1, pp. 287–288. Neither book states it on the torus. Brezis, Proposition 9.3, includes $p=\infty$; Remark 6, p. 269, also includes $p=1$ for the implication from Sobolev membership to the translation bound. Evans's compactness remark on p. 289 likewise includes $p=\infty$. This statement deliberately retains only $1\le p<\infty$.

The proof route described here first proves the estimate for smooth periodic functions and then uses their density in the Sobolev graph norm. That density fails in general in $W^{1,\infty}$ in positive dimension, which is why this formulation leaves out the endpoint. The endpoint estimate is nevertheless true on the torus: a Lipschitz representative satisfies the stronger bound $\|u(\cdot+h)-u\|_{L^\infty}\le |h|_2\sum_i\|\partial_i u\|_{L^\infty}$, by integration along coordinate segments. For $d\ge1$ this implies the displayed bound with the extra factor $d$; for $d=0$ the translate is the identity and both sides vanish. The endpoint $p=\infty$ is left to a separate result.

The constant $d\sum_i\|\partial_i u\|_p$ is coarser than the usual $\|\nabla u\|_p$; it is enough for compactness. The translate is written with Mathlib's `Lp.compMeasurePreserving` for addition of $q(h)$, so the statement uses no production-only definition.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusRellich`

**Lean:** `AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le`, in `AnalysisBase.Sobolev.TorusRellich`

```lean
AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : p ≠ ⊤) (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (h : EuclideanSpace ℝ (Fin d)) :
  ‖(MeasureTheory.Lp.compMeasurePreserving (fun x => x + AnalysisBase.Domains.torusQuotient d h) ⋯)
          (AnalysisBase.Sobolev.Torus.value u) -
        AnalysisBase.Sobolev.Torus.value u‖ ≤
    ↑d * ‖h‖ * ∑ i, ‖(AnalysisBase.Sobolev.Torus.gradient i) u‖
```

**Proof record:** [[Torus-Sobolev-Translation-Estimate.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
