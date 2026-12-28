---
type: "definition"
title: "Derivative multiplier, Fourier series and Hermitian condition"
summary: "The multiplier 2 pi i k, the Fourier series of a sequence over the integers and the condition c(-k) equal to the conjugate of c(k)."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.diffFourier", "AnalysisBase.FunctionalAnalysis.evalFourier", "AnalysisBase.FunctionalAnalysis.RealFourier"]
sources: []
authored_by: ["claude"]
---

## Statement

For $c:\mathbb Z\to\mathbb C$ the derivative multiplier is $(Dc)_k=2\pi i\,k\,c_k$. The Fourier series is $(Fc)(a)=\sum_{k\in\mathbb Z}c_ke^{2\pi ika}$ for $a\in\mathbb R$, where the sum is that of the series, equal to $0$ if it is not summable. The sequence $c$ is Hermitian if $c_{-k}=\overline{c_k}$ for all $k\in\mathbb Z$.

## Why it matters

They carry derivatives and reality of functions on the circle to the coefficients, see [[Wiener-Algebra-Derivative-Estimate]] and [[Wiener-Algebra-Fourier-Series]].

## Fidelity

A project definition, adapted from a private formalization of a paper by the author. The Hermitian condition is stated with the Lean `star`, which is complex conjugation on the complex numbers.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.diffFourier`, in `AnalysisBase.Spec.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.diffFourier (c : ℤ → ℂ) (k : ℤ) : ℂ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
