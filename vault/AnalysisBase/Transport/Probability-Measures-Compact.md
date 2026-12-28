---
type: "theorem"
title: "Compactness of probability measures on a compact metric space"
summary: "On a compact metric space, the space of Borel probability measures equipped with the topology of narrow convergence is compact."
tags: ["analysis", "optimal-transport", "measure-theory", "compactness"]
aliases: []
lean: ["AnalysisBase.Transport.compactSpace_probabilityMeasure"]
challenge: "Challenges.AnalysisBase.Transport.NarrowConvergence"
sources: ["Bog07"]
authored_by: ["antigravity"]
---

## Statement

Let $(X, d)$ be a compact metric space equipped with its Borel $\sigma$-algebra. Then the space $\mathcal{P}(X)$ of Borel probability measures on $X$, endowed with the topology of narrow convergence, is compact.

## Why it matters

Compactness of $\mathcal{P}(X)$ on compact domains (such as the torus or a closed bounded domain) immediately yields existence of minimizers for narrowly lower semicontinuous variational functionals, including Kantorovich optimal transport plans.

## Proof idea

Directly invokes Mathlib's `CompactSpace (ProbabilityMeasure X)` instance (`instCompactSpaceProbabilityMeasure`).

## Fidelity

This is Bogachev (2007), Vol. II, §8.9, Theorem 8.9.3(i), printed p. 213. While Bogachev's theorem and Mathlib's underlying instance hold for any compact Hausdorff Borel space, the Lean theorem specializes to `[MetricSpace X] [CompactSpace X]` to match the metric-space setting of the transport chapter.

Vacuity check: any compact metric space with its Borel $\sigma$-algebra (such as $[0, 1]$ or a torus) satisfies all hypotheses, and `CompactSpace (ProbabilityMeasure X)` is the standard topological compactness class on the narrow topology.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.NarrowConvergence`

**Lean:** `AnalysisBase.Transport.compactSpace_probabilityMeasure`, in `AnalysisBase.Transport.NarrowConvergence`

```lean
AnalysisBase.Transport.compactSpace_probabilityMeasure.{u_1} (X : Type u_1) [MetricSpace X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
  CompactSpace (MeasureTheory.ProbabilityMeasure X)
```

**Proof record:** [[Probability-Measures-Compact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
