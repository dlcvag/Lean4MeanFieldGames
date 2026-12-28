---
type: "theorem"
title: "Weakly and Weak-* Bounded Sets Are Norm-Bounded"
summary: "In a real Banach space, a subset of E is norm-bounded if and only if its image under every continuous linear functional is bounded, and a subset of E' is norm-bounded if and only if its evaluations at every vector are bounded."
tags: ["analysis", "functional-analysis", "banach-spaces", "banach-steinhaus", "weak-topology"]
aliases: ["Brezis Corollary 2.4", "Brezis Corollary 2.5"]
lean: ["AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space with continuous dual $E'$, let $B \subseteq E$, and let $B' \subseteq E'$. Then:
- $B$ is norm-bounded in $E$ if and only if for every $f \in E'$, the image $f(B)$ is bounded in $\mathbb{R}$;
- $B'$ is norm-bounded in $E'$ if and only if for every $x \in E$, the evaluation set $\{f(x) \mid f \in B'\}$ is bounded in $\mathbb{R}$.

## Why it matters

Weakly convergent sequences and weak-* convergent sequences are automatically norm-bounded in Banach spaces, a routine step in compactness and passage-to-the-limit arguments.

## Proof idea

The forward implications follow from Lipschitz continuity of bounded linear functionals and evaluation maps. For the reverse implications, Banach–Steinhaus applied to the family of evaluations $\{J(x) \mid x \in B\} \subseteq E''$ (using completeness of $E'$ and isometry of $J : E \hookrightarrow E''$) bounds $B$, and Banach–Steinhaus applied to $B' \subseteq \mathcal{L}(E, \mathbb{R})$ (using completeness of $E$) bounds $B'$.

## Fidelity

This combines Brezis (2011), Corollaries 2.4 and 2.5, printed pp. 33–34, into a conjunction of two equivalences (adding the immediate forward directions alongside Brezis's reverse implications). Boundedness is Mathlib's `Bornology.IsBounded`. Vacuity check: holds for any subsets $B \subseteq E$ and $B' \subseteq E'$ of a real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

**Lean:** `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

```lean
AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (B : Set E)
  (B' : Set (StrongDual ℝ E)) :
  (Bornology.IsBounded B ↔ ∀ (f : StrongDual ℝ E), Bornology.IsBounded (⇑f '' B)) ∧
    (Bornology.IsBounded B' ↔ ∀ (x : E), Bornology.IsBounded ((fun f => f x) '' B'))
```

**Proof record:** [[Weakly-Bounded-Set-Is-Bounded.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
