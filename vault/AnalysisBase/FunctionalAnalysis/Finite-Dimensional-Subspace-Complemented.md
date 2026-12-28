---
type: "theorem"
title: "Closedness and Complementation of Finite-Dimensional Perturbations"
summary: "In a real Banach space, a finite-dimensional subspace X is closed and topologically complemented, M + X is closed for any closed subspace M, and M + X is topologically complemented if and only if M is."
tags: ["analysis", "functional-analysis", "banach-spaces", "complemented-subspaces"]
aliases: ["Brezis Proposition 11.4"]
lean: ["AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, let $M \subseteq E$ be a closed linear subspace, and let $X \subseteq E$ be a finite-dimensional linear subspace. Then:
- $X$ is closed in $E$;
- $X$ admits a closed topological complement in $E$;
- $M + X$ is closed in $E$;
- $M + X$ admits a closed topological complement in $E$ if and only if $M$ admits a closed topological complement in $E$.

## Why it matters

Adding or removing a finite-dimensional subspace preserves both closedness and topological complementation, which is the algebraic-topological foundation of Fredholm operator decompositions.

## Proof idea

Finite-dimensional subspaces are closed and complemented (by extending a dual basis via Hahn–Banach), and adding a finite-dimensional subspace to a closed subspace preserves closedness. If $W$ is a closed complement of $M + X$, choosing a complement $X'$ of $M \cap X$ in $X$ makes $W + X'$ a closed complement of $M$. Conversely, if $N$ is a closed complement of $M$, then $Y = (M + X) \cap N$ is finite-dimensional, so intersecting $N$ with a closed complement of $Y$ yields a closed complement of $M + X$.

## Fidelity

This is Brezis (2011), Proposition 11.4 (printed p. 350), together with Proposition 11.1 (printed p. 349) and Section 2.4, Example 1. Topological complementation is Mathlib's `Submodule.ClosedComplemented`. Vacuity check: holds for any closed subspace $M$ and finite-dimensional subspace $X$ of a real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension`

**Lean:** `AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

```lean
AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (M X : Submodule ℝ E)
  (hM : IsClosed ↑M) [FiniteDimensional ℝ ↥X] :
  IsClosed ↑X ∧
    X.ClosedComplemented ∧ IsClosed ↑(M ⊔ X) ∧ ((M ⊔ X).ClosedComplemented ↔ M.ClosedComplemented)
```

**Proof record:** [[Finite-Dimensional-Subspace-Complemented.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
