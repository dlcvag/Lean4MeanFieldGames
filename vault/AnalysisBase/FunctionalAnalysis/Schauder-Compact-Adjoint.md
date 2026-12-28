---
type: "theorem"
title: "Schauder's Theorem on Compact Adjoints"
summary: "A bounded linear operator between real Banach spaces is compact if and only if its Banach adjoint is compact."
tags: ["analysis", "functional-analysis", "compact-operators", "banach-spaces"]
aliases: ["Brezis Theorem 6.4", "Schauder's Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces and let $T : E \to F$ be a continuous linear operator with Banach adjoint $T^* : F' \to E'$ given by precomposition $(T^* v)(x) = v(T x)$. Then $T$ is a compact operator if and only if $T^*$ is a compact operator.

## Why it matters

Schauder's theorem passes compactness to the dual operator, which is essential for proving the Fredholm alternative and spectral duality for compact perturbations of the identity.

## Proof idea

If $T$ is compact, the image of the unit ball $T(B_E)$ is totally bounded, so approximating $T(B_E)$ by a finite $\varepsilon/4$-net and restricting unit-ball functionals in $F'$ to that finite set yields a finite $\varepsilon$-net for $T^*(B_{F'})$ (an Arzelà–Ascoli argument). For the converse, applying the forward direction to $T^*$ shows $T^{**}$ is compact, and restricting to the isometric canonical embedding $E \hookrightarrow E''$ gives compactness of $T$.

## Fidelity

This is Brezis (2011), Theorem 6.4 (Schauder), printed p. 159. Compactness is Mathlib's `IsCompactOperator` and the Banach adjoint is `(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`. Vacuity check: holds for any continuous linear operator between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

```lean
AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) :
  IsCompactOperator ⇑T ↔ IsCompactOperator ⇑(ContinuousLinearMap.precomp ℝ T)
```

**Proof record:** [[Schauder-Compact-Adjoint.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
