---
type: "theorem"
title: "Prokhorov's theorem"
summary: "On a Polish space, a set of Borel probability measures has compact closure in the narrow topology if and only if it is tight."
tags: ["analysis", "optimal-transport", "measure-theory", "compactness"]
aliases: []
lean: ["AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet"]
challenge: "Challenges.AnalysisBase.Transport.NarrowConvergence"
sources: ["Bog07"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a Polish space equipped with its Borel $\sigma$-algebra, and let $S \subseteq \mathcal{P}(X)$ be a set of Borel probability measures on $X$. Then the closure $\overline{S}$ of $S$ in $\mathcal{P}(X)$ (with respect to the topology of narrow convergence) is compact if and only if $S$ is tight, i.e., for every $\varepsilon > 0$ there exists a compact set $K \subseteq X$ such that $\mu(X \setminus K) \le \varepsilon$ for all $\mu \in S$.

## Why it matters

Prokhorov's theorem is the standard compactness criterion in the space of probability measures, used to extract narrowly convergent subsequences of transport plans and population distributions in optimal transport and mean-field games.

## Proof idea

Upgrade the Polish topology on $X$ to a compatible complete separable metric via `upgradeIsCompletelyMetrizable X`, and combine Mathlib's `isTightMeasureSet_of_isCompact_closure` and `isCompact_closure_of_isTightMeasureSet`.

## Fidelity

This is Bogachev (2007), Vol. II, §8.6, Theorem 8.6.2, printed p. 202. In Mathlib, `ProbabilityMeasure X` carries the topology of narrow convergence, and since `ProbabilityMeasure X` is metrizable on a Polish space (by the Lévy–Prokhorov metric), compactness of `closure S` is equivalent to relative sequential compactness of $S$.

Vacuity check: any Polish space $X$ with its Borel $\sigma$-algebra (such as $\mathbb{R}^d$) satisfies all typeclass hypotheses, and `IsTightMeasureSet` is applied to the coerced set of Borel probability measures $\{(\mu : \mathrm{Measure}\ X) \mid \mu \in S\}$ with no degenerate defaults.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.NarrowConvergence`

**Lean:** `AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet`, in `AnalysisBase.Transport.NarrowConvergence`

```lean
AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet.{u_1} {X : Type u_1}
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {S : Set (MeasureTheory.ProbabilityMeasure X)} :
  IsCompact (closure S) ↔ MeasureTheory.IsTightMeasureSet {x | ∃ μ ∈ S, ↑μ = x}
```

**Proof record:** [[Prokhorov-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
