---
type: "theorem"
title: "Hausdorff measure vanishes above the ambient Euclidean dimension"
summary: "On R^n, the s-dimensional Hausdorff measure is the zero measure whenever s > n."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_lt"]
challenge: "Challenges.AnalysisBase.Lp.HausdorffBasics"
restates_mathlib: "Real.hausdorffMeasure_of_finrank_lt"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $s \in \mathbb{R}$ satisfy $n < s$, and equip $\mathbb{R}^n$ with the Euclidean metric and its Borel $\sigma$-algebra. Then the unnormalized $s$-dimensional Hausdorff Borel measure $\mathcal{H}^s$ on $\mathbb{R}^n$ is the zero measure.

## Why it matters

Vanishing of $\mathcal{H}^s$ on $\mathbb{R}^n$ for $s > n$ shows that the Hausdorff dimension of $\mathbb{R}^n$ (and of any subset of $\mathbb{R}^n$) is at most $n$.

## Proof idea

This specializes Mathlib's `Real.hausdorffMeasure_of_finrank_lt` to $E = \mathbb{R}^n$, which uses $\dim_H(\mathbb{R}^n) = \operatorname{finrank}_{\mathbb{R}}(\mathbb{R}^n) = n < s$ to conclude $\mathcal{H}^s(\mathbb{R}^n) = 0$.

## Fidelity

Evans and Gariepy (2015), Section 2.1, Theorem 2.2(iii), printed p. 84, writes $\mathcal{H}^s \equiv 0$ on $\mathbb{R}^n$ for all $s > n$. This declaration restates Mathlib's `Real.hausdorffMeasure_of_finrank_lt` specialized from a general finite-dimensional real normed space $E$ to `EuclideanSpace ℝ (Fin n)`. In Lean, `μH[s]` is a Borel `Measure` without the book's normalizing factor $\alpha(s)/2^s$; since $\alpha(s)/2^s > 0$ for $s > n \ge 0$, vanishing of `μH[s]` as a Borel measure is equivalent to $\mathcal{H}^s(A) = 0$ for all $A \subseteq \mathbb{R}^n$ (because `(μH[s] : Measure _) = 0` implies `μH[s] univ = 0` and hence `μH[s] A = 0` for every subset $A$).

## References

- [@evansgariepy2015, Theorem 2.2(iii), p. 84] exact: `H^s` vanishes on `R^n` for `s > n`; Lean states it as the zero Borel measure with Mathlib's unnormalized `H^s` (no factor `alpha(s)/2^s`), which is equivalent since that factor is positive. Anchor: "Properties of Hausdorff measure".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HausdorffBasics`

**Lean:** `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_lt`, in `AnalysisBase.Lp.HausdorffBasics`

```lean
AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_lt {n : ℕ} {s : ℝ} (h : ↑n < s) :
  MeasureTheory.Measure.hausdorffMeasure s = 0
```

**Proof record:** [[Hausdorff-Measure-Above-Dimension-Vanishes.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
