---
type: "theorem"
title: "Zero-dimensional Hausdorff measure equals counting measure"
summary: "On any extended metric space equipped with its Borel sigma-algebra, 0-dimensional Hausdorff measure coincides with counting measure."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.hausdorffMeasure_zero_eq_count"]
challenge: "Challenges.AnalysisBase.Lp.HausdorffBasics"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be an extended metric space equipped with its Borel $\sigma$-algebra. As Borel measures on $X$, the $0$-dimensional Hausdorff measure $\mathcal{H}^0$ equals the counting measure on $X$ (which assigns to each Borel set $A \subseteq X$ its cardinality if $A$ is finite, and $\infty$ if $A$ is infinite).

## Why it matters

Identifying $\mathcal{H}^0$ with counting measure anchors the dimension scale of Hausdorff measures at $s = 0$, matching the discrete fiber-counting term in the area and coarea formulas when domain and target dimensions coincide.

## Proof idea

In an extended metric space, singletons are closed (hence Borel) and satisfy $\mathcal{H}^0(\{x\}) = 1$. Finite additivity on disjoint singletons gives $\mathcal{H}^0(F) = \#F$ for every finite set $F$; if a Borel set $A$ is infinite, it contains finite subsets of arbitrarily large cardinality $N$, so $\mathcal{H}^0(A) \ge N$ for all $N \in \mathbb{N}$ and thus $\mathcal{H}^0(A) = \infty$.

## Fidelity

Evans and Gariepy (2015), Section 2.1, Theorem 2.2(i), printed p. 84. The book states $\mathcal{H}^0$ is counting measure as outer measures on all subsets of $\mathbb{R}^n$; Lean states the equality of Borel measures `(μH[0] : Measure X) = Measure.count` on any `[EMetricSpace X] [MeasurableSpace X] [BorelSpace X]`. Although Mathlib omits the book's normalizing factor $\alpha(s)/2^s$ in general, at $s = 0$ the book sets $\alpha(0) = 1$ and $2^0 = 1$, so the two normalizations agree identically.

## References

- [@evansgariepy2015, Theorem 2.2(i), p. 84] generalized: ours is an equality of Borel measures on any extended metric space, where the book has `H^0` as counting measure on subsets of `R^n`. Anchor: "Properties of Hausdorff measure".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HausdorffBasics`

**Lean:** `AnalysisBase.Lp.hausdorffMeasure_zero_eq_count`, in `AnalysisBase.Lp.HausdorffBasics`

```lean
AnalysisBase.Lp.hausdorffMeasure_zero_eq_count.{u_1} {X : Type u_1} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] :
  MeasureTheory.Measure.hausdorffMeasure 0 = MeasureTheory.Measure.count
```

**Proof record:** [[Hausdorff-Measure-Zero-Is-Counting.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
