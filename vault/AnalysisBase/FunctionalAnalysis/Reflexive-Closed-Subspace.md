---
type: "theorem"
title: "Closed subspaces of reflexive spaces"
summary: "A closed subspace of a reflexive space is reflexive."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Reflexive"
task: "REFLEXIVE-SUBSPACE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual $X''$ is surjective. If $X$ is reflexive and $S \subseteq X$ is a closed subspace, then $S$ is reflexive.

## Why it matters

$W^{1,p}$ is a closed subspace of a product of $L^p$ spaces, and this is how its reflexivity follows. The sibling proved reflexivity only for the ambient product.

## Proof idea

An element of $S''$ gives an element of $X''$ by restricting functionals. It is represented by some $x \in X$, and Hahn–Banach shows $x \in S$.

## Fidelity

This is Brezis (2011), Proposition 3.20. Reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`, because Mathlib has no predicate for it on normed spaces, and a space that is reflexive in this sense is automatically complete.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Reflexive`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed`, in `AnalysisBase.FunctionalAnalysis.Reflexive`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X))
  (S : Submodule ℝ X) (hS : IsClosed ↑S) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥S)
```

**Proof record:** [[Reflexive-Closed-Subspace.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
