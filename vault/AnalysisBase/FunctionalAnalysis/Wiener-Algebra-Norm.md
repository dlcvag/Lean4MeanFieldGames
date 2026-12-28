---
type: "definition"
title: "Analytic Wiener norm on sequences over the integers"
summary: "The weighted l1 norm with weight e^{rho|k|}, and summability in it."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.WienerSummable", "AnalysisBase.FunctionalAnalysis.wienerNorm"]
sources: []
authored_by: ["claude"]
---

## Statement

For $\rho\in\mathbb R$ and $c:\mathbb Z\to\mathbb C$, $c$ is summable in the Wiener scale at level $\rho$ (written $c\in A_\rho$) if $\sum_{k\in\mathbb Z}|c_k|e^{\rho|k|}<\infty$, and $\|c\|_\rho=\sum_{k\in\mathbb Z}|c_k|e^{\rho|k|}$, which is the sum of that series, and $0$ when the series is not summable.

## Why it matters

For $\rho>0$, the sequences in $A_\rho$ are the Fourier coefficients of functions on the circle that extend analytically to a strip, see [[Wiener-Algebra-Convolution-Bound]].

## Fidelity

A project definition, adapted from a private formalization of a paper by the author. The norm is the sum of the series, so it is $0$ outside $A_\rho$, and the statements that use it assume membership explicitly.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.WienerSummable`, in `AnalysisBase.Spec.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.WienerSummable (ρ : ℝ) (c : ℤ → ℂ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
