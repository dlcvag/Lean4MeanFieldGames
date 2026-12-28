---
type: "theorem"
title: "Weak sequential compactness"
summary: "In a reflexive space with a separable dual, bounded sequences have weakly convergent subsequences."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Reflexive"
task: "REFLEXIVE-WEAK-SEQ"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual $X''$ is surjective. If $X$ is reflexive, $X'$ is separable, and $(u_n)$ is a bounded sequence in $X$, then there are $x \in X$ and a subsequence $(u_{n_k})$ with $f(u_{n_k}) \to f(x)$ for every $f \in X'$.

## Why it matters

It's the compactness behind every limit passage in the stationary paper.

## Proof idea

Sequential Banach–Alaoglu in the bidual, which is Mathlib's `WeakDual.isSeqCompact_closedBall`, then reflexivity.

## Fidelity

Weak convergence is written out against every functional, so no weak topology appears in the statement. Brezis (2011), Theorem 3.18, needs only reflexivity. The separable dual is an extra hypothesis here, which is what the sibling proved and what applications on a separable measure space supply, and removing it would be a later target. Reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`, because Mathlib has no predicate for it on normed spaces, and a space that is reflexive in this sense is automatically complete.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Reflexive`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.Reflexive`

```lean
AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X))
  [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] {u : ℕ → X}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ x φ,
    StrictMono φ ∧
      ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f x))
```

**Proof record:** [[Weak-Sequential-Compactness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
