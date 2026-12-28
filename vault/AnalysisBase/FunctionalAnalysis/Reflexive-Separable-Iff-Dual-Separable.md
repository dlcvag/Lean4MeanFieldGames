---
type: "theorem"
title: "Reflexivity and Separability of a Banach Space and Its Dual"
summary: "A real Banach space is reflexive and separable if and only if its continuous dual is reflexive and separable."
tags: ["analysis", "functional-analysis", "banach-spaces", "reflexivity", "separability"]
aliases: ["Brezis Corollary 3.27"]
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_and_separableSpace_iff_strongDual"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Separability"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space with continuous dual $E'$. Then $E$ is reflexive and separable if and only if $E'$ is reflexive and separable.

## Why it matters

For reflexive Banach spaces, separability passes freely between $E$ and $E'$, which immediately gives metrizability of both weak and weak-* closed unit balls.

## Proof idea

Reflexivity of $E$ is equivalent to reflexivity of $E'$ (Brezis Corollary 3.21). If $E$ is reflexive and separable, the canonical surjection $E \to E''$ makes $E''$ separable, so $E'$ is separable by Theorem 3.26 applied to $E'$. Conversely, if $E'$ is separable, $E$ is separable directly by Theorem 3.26.

## Fidelity

This is Brezis (2011), Corollary 3.27, printed p. 73. Reflexivity is `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ _)` and separability is `TopologicalSpace.SeparableSpace`. Vacuity check: holds for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Separability`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_and_separableSpace_iff_strongDual`, in `AnalysisBase.FunctionalAnalysis.Separability`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_and_separableSpace_iff_strongDual.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E) ∧ TopologicalSpace.SeparableSpace E ↔
    Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) ∧
      TopologicalSpace.SeparableSpace (StrongDual ℝ E)
```

**Proof record:** [[Reflexive-Separable-Iff-Dual-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
