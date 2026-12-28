---
type: "theorem"
title: "Weak sequential compactness in reflexive spaces"
summary: "In a reflexive space, bounded sequences have weakly convergent subsequences."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral"
task: "EBERLEIN-SMULIAN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual is surjective. If $X$ is reflexive and $(u_n)$ is a bounded sequence in $X$, then there are $x \in X$ and a subsequence $(u_{n_k})$ with $f(u_{n_k}) \to f(x)$ for every $f \in X'$.

## Why it matters

It removes the separable-dual hypothesis from [[Weak-Sequential-Compactness]], so it applies to $L^p$ without separability of the measure.

## Proof idea

Pass to the closed span $M$ of the sequence, which is separable and, by [[Reflexive-Closed-Subspace]], reflexive. Then $M''$ is separable, so $M'$ is too, and [[Weak-Sequential-Compactness]] applies in $M$. Functionals on $X$ restrict to $M$.

## Fidelity

This is Brezis (2011), Theorem 3.18, printed p. 69, which needs only reflexivity. The full Eberlein–Šmulian theorem, an equivalence for weakly closed sets, isn't stated. Weak convergence is written out against every functional, so no weak topology appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

```lean
AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {u : ℕ → X}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ x φ,
    StrictMono φ ∧
      ∀ (f : StrongDual ℝ X), Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f x))
```

**Proof record:** [[Eberlein-Smulian-Sequential.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
