---
type: "theorem"
title: "Finite-Defect Complementation Criterion"
summary: "If two closed subspaces G and L of a real Banach space satisfy G + L + X_1 = E and G cap L subset X_2 for finite-dimensional subspaces X_1 and X_2, then both G and L are topologically complemented."
tags: ["analysis", "functional-analysis", "banach-spaces", "complemented-subspaces"]
aliases: ["Brezis Proposition 11.7"]
lean: ["AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $G, L \subseteq E$ be closed linear subspaces. Suppose there exist finite-dimensional linear subspaces $X_1, X_2 \subseteq E$ such that $G + L + X_1 = E$ and $G \cap L \subseteq X_2$. Then both $G$ and $L$ admit closed topological complements in $E$.

## Why it matters

This criterion shows that two closed subspaces that are almost complementary—up to finite-dimensional overlap and finite-dimensional defect—must each be topologically complemented.

## Proof idea

First assume $G \cap L = \{0\}$: choosing a complement $X'$ of $(G + L) \cap X_1$ in $X_1$ makes $L + X'$ a closed algebraic (hence topological, by the open mapping theorem) complement of $G$. In the general case, $G \cap L \subseteq X_2$ is finite-dimensional, so it admits a closed complement $W$ in $E$; applying the disjoint case to $G$ and $L \cap W$ yields a closed complement of $G$, and symmetry gives the result for $L$.

## Fidelity

This is Brezis (2011), Proposition 11.7, printed p. 352. Complementation is Mathlib's `Submodule.ClosedComplemented`. Vacuity check: satisfied by any complementary pair of closed subspaces with $X_1 = X_2 = \{0\}$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension`

**Lean:** `AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

```lean
AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G L X₁ X₂ : Submodule ℝ E)
  (hG : IsClosed ↑G) (hL : IsClosed ↑L) [FiniteDimensional ℝ ↥X₁] [FiniteDimensional ℝ ↥X₂]
  (h_sup : G ⊔ L ⊔ X₁ = ⊤) (h_inf : G ⊓ L ≤ X₂) : G.ClosedComplemented ∧ L.ClosedComplemented
```

**Proof record:** [[Finite-Defect-Complement-Criterion.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
