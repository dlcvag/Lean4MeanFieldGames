---
type: "theorem"
title: "Products of reflexive spaces"
summary: "A finite product of reflexive spaces is reflexive."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_prod"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Reflexive"
task: "REFLEXIVE-PROD"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual $X''$ is surjective. If $X$ and $Y$ are reflexive, then $X \times Y$ is reflexive.

## Why it matters

The stationary paper works on $L^{\bar\beta} \times W^{1,\bar\gamma}$, which is built as a product.

## Proof idea

A functional on $(X \times Y)'$ splits into functionals on $X'$ and $Y'$, each represented by reflexivity.

## Fidelity

A standard fact, used without a numbered statement in Brezis (2011). Reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`, because Mathlib has no predicate for it on normed spaces, and a space that is reflexive in this sense is automatically complete. Lean's product carries the sup norm, and reflexivity doesn't depend on the choice of equivalent norm.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Reflexive`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_prod`, in `AnalysisBase.FunctionalAnalysis.Reflexive`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_prod.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X))
  (hY : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ Y)) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (X × Y))
```

**Proof record:** [[Reflexive-Product.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
