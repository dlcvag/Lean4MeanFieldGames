---
type: "theorem"
title: "Weak Compactness of Bounded Closed Convex Sets in Reflexive Spaces"
summary: "Every bounded, closed, convex subset of a reflexive real normed space is compact in the weak topology."
tags: ["analysis", "functional-analysis", "reflexivity", "weak-topology", "convex"]
aliases: ["Brezis Corollary 3.22"]
lean: ["AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Kakutani"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a reflexive real normed space (meaning the canonical embedding $E \to E''$ is surjective), and let $K \subseteq E$ be a bounded, closed, convex subset. Then $K$ is compact in the weak topology $\sigma(E, E')$.

## Why it matters

This is the direct compactness principle used in the direct method of the calculus of variations to extract weakly convergent minimizing nets or sequences from bounded closed convex constraint sets.

## Proof idea

Because $K$ is bounded and $E$ is reflexive, its weak closure is weakly compact (by Banach–Alaoglu in $E''$). Because $K$ is norm-closed and convex, Mazur's lemma (`Convex.toWeakSpace_closure`) ensures $K$ is already weakly closed, hence weakly compact.

## Fidelity

This is Brezis (2011), Corollary 3.22, printed p. 71. The Lean statement omits `[CompleteSpace E]` because reflexivity already implies completeness and Mathlib's `NormedSpace.isCompact_closure_of_isBounded` does not require it. Vacuity check: holds for any bounded closed convex subset $K$ of a reflexive real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Kakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

```lean
AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hE : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E)) {K : Set E}
  (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_bdd : Bornology.IsBounded K) :
  IsCompact (⇑(toWeakSpace ℝ E) '' K)
```

**Proof record:** [[Closed-Convex-Bounded-Weakly-Compact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
