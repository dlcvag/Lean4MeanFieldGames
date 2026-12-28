---
type: "theorem"
title: "Fourier series of analytic Wiener sequences"
summary: "The Fourier series of a sequence in A_0 is periodic, turns convolution into product and the convolution exponential into exp, is real for Hermitian coefficients and is differentiable termwise when rho is positive."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.evalFourier_periodic", "AnalysisBase.FunctionalAnalysis.evalFourier_real", "AnalysisBase.FunctionalAnalysis.evalFourier_conv", "AnalysisBase.FunctionalAnalysis.evalFourier_expWiener", "AnalysisBase.FunctionalAnalysis.hasDerivAt_evalFourier"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

With $A_\rho$ as in [[Wiener-Algebra-Convolution-Bound]], for $c:\mathbb Z\to\mathbb C$ and $a\in\mathbb R$ let $(Fc)(a)=\sum_{k\in\mathbb Z}c_ke^{2\pi ika}$. Then:

* $(Fc)(a+1)=(Fc)(a)$ for every $c$;
* if $c\in A_0$ is Hermitian, so $c_{-k}=\overline{c_k}$ for all $k$, then $(Fc)(a)$ is real;
* if $a,b\in A_0$, then $F(a*b)=F(a)F(b)$;
* if $c\in A_0$, then $F(\exp^*c)=\exp(F(c))$, where $\exp^*$ is defined in [[Wiener-Algebra-Exponential-Bound]];
* if $\rho>0$ and $c\in A_\rho$, then $Fc$ is differentiable on $\mathbb R$ with $(Fc)'=F(Dc)$, where $(Dc)_k=2\pi ik\,c_k$ as in [[Wiener-Algebra-Derivative-Estimate]].

The definitions are [[Wiener-Algebra-Norm]], [[Wiener-Algebra-Convolution]] and [[Wiener-Algebra-Fourier-Operations]].

## Why it matters

It identifies the algebra $A_\rho$ with a class of analytic functions on the circle, convolution with multiplication and $\exp^*$ with the exponential, so computations in coefficient space carry over to functions.

## Proof idea

Absolute summability of $c\in A_0$ makes all series converge absolutely. Periodicity is $e^{2\pi ik}=1$. Reality follows by the substitution $k\mapsto-k$. The product formula is the Cauchy product of two absolutely summable series, and the exponential formula exchanges the two summations. Termwise differentiation follows from Mathlib's theorem on differentiating series with summable derivative bounds, since $\sum|k||c_k|<\infty$ for $\rho>0$.

## Fidelity

No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author. The hypotheses $c\in A_0$ and $\rho>0$ are exactly those the Lean statements assume.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra`

**Lean:** `AnalysisBase.FunctionalAnalysis.evalFourier_periodic`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.evalFourier_periodic (c : ℤ → ℂ) (a : ℝ) :
  AnalysisBase.FunctionalAnalysis.evalFourier c (a + 1) =
    AnalysisBase.FunctionalAnalysis.evalFourier c a
```

**Proof record:** [[Wiener-Algebra-Fourier-Series.proof]]

## Lean dependencies

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]
<!-- generated:end -->
