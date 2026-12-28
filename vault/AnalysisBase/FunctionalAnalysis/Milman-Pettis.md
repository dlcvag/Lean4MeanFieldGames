---
type: "theorem"
title: "The Milman--Pettis theorem"
summary: "A uniformly convex Banach space is reflexive."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral"
task: "MILMAN-PETTIS"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual is surjective. Every uniformly convex real Banach space is reflexive.

## Why it matters

With [[Lp-Uniformly-Convex]], it gives reflexivity of $L^p$ on any measure space for $1 < p < \infty$, without duality, and it's a Mathlib TODO.

## Proof idea

Given $\xi$ in the bidual with norm one, use Goldstine's theorem to find a net in the unit ball converging weakly-* to $\xi$, and show it's Cauchy in norm by uniform convexity.

## Fidelity

This is Brezis (2011), Theorem 3.31, printed p. 77. Uniform convexity is Mathlib's `UniformConvexSpace`. Completeness is assumed, as in the source, since the theorem fails without it. Reflexivity is surjectivity onto the bidual, since Mathlib has no predicate for it on normed spaces.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace`, in `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X] :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)
```

**Proof record:** [[Milman-Pettis.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
