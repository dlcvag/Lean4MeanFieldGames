---
type: "theorem"
title: "Reflexivity of a Banach Space and Its Dual"
summary: "A real Banach space is reflexive if and only if its continuous dual is reflexive."
tags: ["analysis", "functional-analysis", "banach-spaces", "reflexivity"]
aliases: ["Brezis Corollary 3.21"]
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Kakutani"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space with continuous dual $E'$. Then $E$ is reflexive (the canonical embedding $E \to E''$ is surjective) if and only if $E'$ is reflexive (the canonical embedding $E' \to E'''$ is surjective).

## Why it matters

Passing reflexivity back and forth between $E$ and $E'$ lets weak compactness and duality arguments apply symmetrically to primal spaces and their duals.

## Proof idea

If $J_E : E \to E''$ is surjective, any $\Psi \in E'''$ pulls back to $f = \Psi \circ J_E \in E'$, which represents $\Psi$ on $E''$, so $E'$ is reflexive. Conversely, if $E'$ is reflexive, the same argument shows $E''$ is reflexive; since $J_E(E)$ is a closed subspace of the reflexive space $E''$, it is reflexive, and the isometric isomorphism $E \cong J_E(E)$ transfers reflexivity back to $E$.

## Fidelity

This is Brezis (2011), Corollary 3.21, printed pp. 70–71. Reflexivity is `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ _)`. Vacuity check: holds for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Kakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E) ↔
    Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E))
```

**Proof record:** [[Reflexive-Iff-Dual-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
