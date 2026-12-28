---
type: "theorem"
title: "Schauder's Theorem for Normed Domains over R or C"
summary: "A continuous linear operator from a normed space X to a Banach space Y over R or C is compact if and only if its Banach adjoint is compact."
tags: ["analysis", "functional-analysis", "compact-operators", "adjoints"]
aliases: ["Friedman Theorem 5.1.4", "Schauder's Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.isCompactOperator_iff_isCompactOperator_precomp"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ be a normed vector space over $\mathbb{K}$, let $Y$ be a Banach space over $\mathbb{K}$, and let $T : X \to Y$ be a continuous $\mathbb{K}$-linear operator with Banach adjoint $T^* : Y^* \to X^*$ given by $(T^* y^*)(x) = y^*(T x)$. Then $T$ is a compact operator if and only if $T^*$ is a compact operator.

## Why it matters

This generalizes Schauder's theorem to both real and complex scalars and removes the completeness requirement on the domain $X$.

## Proof idea

If $T$ is compact, covering $T(B_X)$ by a finite $\varepsilon / 4$-net and restricting $B_{Y^*}$ to that finite set produces a finite $\varepsilon$-net for $T^*(B_{Y^*})$ (which is complete in $X^*$, hence relatively compact). Conversely, if $T^*$ is compact, the forward direction makes $T^{**}$ compact, so $J_Y \circ T = T^{**} \circ J_X$ is compact; since $J_Y$ is an isometry and $Y$ is complete, $T(B_X)$ is totally bounded with compact closure.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 5.1.4, printed p. 187 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Matches Friedman's exact hypotheses (`[RCLike 𝕜]`, `[CompleteSpace Y]`, no completeness on `X`), generalizing `CompactOperators.schauder_compact_adjoint`. Vacuity check: holds for any `T : X →L[𝕜] Y` with `[CompleteSpace Y]`, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.isCompactOperator_iff_isCompactOperator_precomp`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

```lean
AnalysisBase.FunctionalAnalysis.isCompactOperator_iff_isCompactOperator_precomp.{u_1, u_2, u_3}
  {𝕜 : Type u_1} {X : Type u_2} {Y : Type u_3} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) :
  IsCompactOperator ⇑T ↔ IsCompactOperator ⇑(ContinuousLinearMap.precomp 𝕜 T)
```

**Proof record:** [[Schauder-Compact-Adjoint-Normed.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
