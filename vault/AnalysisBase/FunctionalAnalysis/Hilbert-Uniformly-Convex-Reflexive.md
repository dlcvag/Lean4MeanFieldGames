---
type: "theorem"
title: "Hilbert spaces are uniformly convex and reflexive"
summary: "Every real Hilbert space is uniformly convex and hence reflexive."
tags: ["analysis", "functional-analysis", "hilbert-space", "reflexivity"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Every real Hilbert space $H$ is uniformly convex, and its canonical evaluation map $J : H \to H''$ into the bidual is surjective (that is, $H$ is reflexive).

## Why it matters

Reflexivity of Hilbert spaces underpins weak compactness of bounded sequences in $L^2$ and $H^1$ spaces and is used throughout variational formulations of elliptic and parabolic PDEs and mean-field games.

## Proof idea

Uniform convexity of an inner product space follows from the parallelogram law (provided by Mathlib's `UniformConvexSpace` instance on real inner product spaces). Reflexivity then follows from the Milman–Pettis theorem (`reflexive_of_uniformConvexSpace`).

## Fidelity

This is Brezis (2011), Proposition 5.1, printed p. 132. The Lean statement matches the source in full generality for any real Hilbert space (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), expressing reflexivity as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H)` to match `AnalysisBase.FunctionalAnalysis.Reflexive` and `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`.

Vacuity check: the hypotheses are simply the standard real Hilbert space typeclasses, satisfied by any real Hilbert space (for instance `ℝ`), and neither `UniformConvexSpace H` nor surjectivity of the canonical bidual embedding suffers from degenerate defaults.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive`, in `AnalysisBase.FunctionalAnalysis.HilbertProjection`

```lean
AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
  UniformConvexSpace H ∧ Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ H)
```

**Proof record:** [[Hilbert-Uniformly-Convex-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
