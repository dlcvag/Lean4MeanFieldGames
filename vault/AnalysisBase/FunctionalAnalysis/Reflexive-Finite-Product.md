---
type: "theorem"
title: "Finite products of reflexive spaces"
summary: "A finite product of reflexive spaces is reflexive."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_pi"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Reflexive"
task: "REFLEXIVE-PI"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual $X''$ is surjective. If $E_i$ is reflexive for each $i$ in a finite index set, then $\prod_i E_i$ is reflexive.

## Why it matters

Gradients are $d$-tuples of $L^p$ functions, so the product has $d$ factors.

## Proof idea

As for two factors, one coordinate at a time.

## Fidelity

A standard fact. Reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`, because Mathlib has no predicate for it on normed spaces, and a space that is reflexive in this sense is automatically complete. The product carries the sup norm.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Reflexive`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_pi`, in `AnalysisBase.FunctionalAnalysis.Reflexive`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_pi.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  {E : ι → Type u_2} [(i : ι) → NormedAddCommGroup (E i)] [(i : ι) → NormedSpace ℝ (E i)]
  (hE : ∀ (i : ι), Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (E i))) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ((i : ι) → E i))
```

**Proof record:** [[Reflexive-Finite-Product.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
