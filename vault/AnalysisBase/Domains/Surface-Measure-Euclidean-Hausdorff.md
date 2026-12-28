---
type: "theorem"
title: "The surface measure is the Euclidean Hausdorff measure"
summary: "The normalized n-dimensional Hausdorff measure (ω_n/2^n) μH[n] on ℝ^(n+1) equals Mathlib's Euclidean Hausdorff measure μHE[n]."
tags: ["analysis", "domains", "hausdorff-measure", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.surfaceHausdorff_eq_euclideanHausdorffMeasure"]
challenge: "Challenges.AnalysisBase.Domains.LipschitzArea"
task: "LIPSCHITZ-SURFACE-MEASURE"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\omega_n$ be the volume of the unit ball of $\mathbb R^n$. On $\mathbb R^{n+1}$ the measure
$\mathcal H^n=\frac{\omega_n}{2^n}\mu_H^n$ of [[Boundary-Trace-Definitions]] equals Mathlib's
**Euclidean Hausdorff measure** $\mu_{HE}^n$ (the surface measure of the boundary of a [[Lipschitz-Boundary]] domain is a restriction of $\mathcal H^n$), which is the multiple of $\mu_H^n$ that equals
Lebesgue measure on $\mathbb R^n$.

## Why it matters

The library's traces are stated with $\mathcal H^n$, and Mathlib's and TauCeti's area formulas with
$\mu_{HE}^n$; this identifies the two.

## Proof idea

Both constants turn $\mu_H^n$ into Lebesgue measure on $\mathbb R^n$ (Evans and Gariepy, §2.2,
Theorem 2.5, for $\omega_n/2^n$). Evaluating on the unit ball, whose $\mu_H^n$ measure is then
finite and positive, shows the two constants are equal.

## Fidelity

No source states this identity of two normalizations as a result; it is Evans and Gariepy,
Theorem 2.5, read against Mathlib's definition of $\mu_{HE}^n$. All $n\ge0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.LipschitzArea`

**Lean:** `AnalysisBase.Domains.surfaceHausdorff_eq_euclideanHausdorffMeasure`, in `AnalysisBase.Domains.LipschitzArea`

```lean
AnalysisBase.Domains.surfaceHausdorff_eq_euclideanHausdorffMeasure (n : ℕ) :
  AnalysisBase.Sobolev.surfaceHausdorff n = MeasureTheory.Measure.euclideanHausdorffMeasure n
```

**Proof record:** [[Surface-Measure-Euclidean-Hausdorff.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
<!-- generated:end -->
