---
type: "definition"
title: "Convolution, powers and exponential of sequences over the integers"
summary: "Discrete convolution, its identity, iterated powers and the exponential series."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.convFourier", "AnalysisBase.FunctionalAnalysis.delta0", "AnalysisBase.FunctionalAnalysis.convPow", "AnalysisBase.FunctionalAnalysis.expWiener"]
sources: []
authored_by: ["claude"]
---

## Statement

For $a,b:\mathbb Z\to\mathbb C$ the convolution is $(a*b)_k=\sum_{j\in\mathbb Z}a_jb_{k-j}$, where the sum is that of the series, equal to $0$ if it is not summable. The sequence $\delta_0$ equals $1$ at $0$ and $0$ elsewhere. Powers are $c^{*0}=\delta_0$ and $c^{*(n+1)}=c*c^{*n}$, and $(\exp^*c)_k=\sum_{n\ge0}\frac1{n!}(c^{*n})_k$.

## Why it matters

These operations make the Wiener scale of [[Wiener-Algebra-Norm]] into a convolution algebra, see [[Wiener-Algebra-Convolution-Bound]] and [[Wiener-Algebra-Exponential-Bound]].

## Fidelity

A project definition, adapted from a private formalization of a paper by the author. Sums that are not summable are $0$, as for every infinite sum in Lean, and the statements that use these definitions assume summability.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.convFourier`, in `AnalysisBase.Spec.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.convFourier (a b : ℤ → ℂ) (k : ℤ) : ℂ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
