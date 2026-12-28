---
type: "theorem"
title: "Topological Basis for the Weak Topology"
summary: "Finite intersections of preimages of open subsets of R under continuous linear functionals form a topological basis for the weak topology on a real seminormed space."
tags: ["analysis", "functional-analysis", "weak-topology"]
aliases: ["Brezis Lemma 3.1"]
lean: ["AnalysisBase.FunctionalAnalysis.weakSpace_isTopologicalBasis"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real seminormed space. The family of sets of the form

$$S = \bigcap_{f \in F} \{x \in E \mid f(x) \in U_f\},$$

where $F \subseteq E'$ is a finite set of continuous linear functionals and $U_f \subseteq \mathbb{R}$ is open for each $f \in F$, forms a topological basis for the weak topology $\sigma(E, E')$ on $E$.

## Why it matters

This explicit basis describes all open sets and neighborhoods in the weak topology, providing the concrete starting point for weak continuity, weak closure, and weak compactness arguments.

## Proof idea

The weak topology on `WeakSpace ℝ E` is induced by the evaluation map $x \mapsto (f \mapsto f(x))$ into the product space $\mathbb{R}^{E'}$. Pulling back the standard cylinder-set basis of the product topology (`isTopologicalBasis_pi`) yields the finite-intersection basis.

## Fidelity

This is Brezis (2011), Lemma 3.1, printed pp. 56–57, stated in full generality for any real seminormed space `[SeminormedAddCommGroup E] [NormedSpace ℝ E]` using Mathlib's `WeakSpace ℝ E` and `TopologicalSpace.IsTopologicalBasis`. Vacuity check: holds for every real seminormed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.weakSpace_isTopologicalBasis`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

```lean
AnalysisBase.FunctionalAnalysis.weakSpace_isTopologicalBasis.{u_1} {E : Type u_1}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
  TopologicalSpace.IsTopologicalBasis
    {S | ∃ U F, (∀ f ∈ F, IsOpen (U f)) ∧ S = ⋂ f ∈ F, (fun x => f x) ⁻¹' U f}
```

**Proof record:** [[Weak-Topology-Basis.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
