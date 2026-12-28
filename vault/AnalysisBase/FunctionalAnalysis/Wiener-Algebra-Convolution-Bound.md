---
type: "theorem"
title: "Convolution estimate in the analytic Wiener algebras on the circle"
summary: "The weighted norm with weight e^{rho|k|} is submultiplicative for convolution of sequences on the integers, and the scale decreases in rho."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.wienerSummable_conv", "AnalysisBase.FunctionalAnalysis.wienerNorm_conv_le", "AnalysisBase.FunctionalAnalysis.wienerSummable_mono", "AnalysisBase.FunctionalAnalysis.wienerNorm_mono", "AnalysisBase.FunctionalAnalysis.wienerNorm_add_le"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra"
task: "FOURIER-WIENER-ALGEBRA-ANALYTIC"
sources: []
authored_by: ["claude"]
---

## Statement

For $\rho\in\mathbb R$ and $c:\mathbb Z\to\mathbb C$ say $c\in A_\rho$ if $\|c\|_\rho=\sum_{k\in\mathbb Z}|c_k|e^{\rho|k|}<\infty$, and set $(a*b)_k=\sum_{j\in\mathbb Z}a_jb_{k-j}$. Then:

* if $\rho_1\le\rho_2$ and $c\in A_{\rho_2}$, then $c\in A_{\rho_1}$ and $\|c\|_{\rho_1}\le\|c\|_{\rho_2}$;
* if $a,b\in A_\rho$, then $\|a+b\|_\rho\le\|a\|_\rho+\|b\|_\rho$;
* if $\rho\ge0$ and $a,b\in A_\rho$, then $a*b\in A_\rho$ and $\|a*b\|_\rho\le\|a\|_\rho\|b\|_\rho$.

Here $\|c\|_\rho$ is the sum of the series, which is $0$ if the series is not summable, so each norm inequality is stated for sequences in the relevant $A_\rho$.

The definitions are [[Wiener-Algebra-Norm]], [[Wiener-Algebra-Convolution]] and [[Wiener-Algebra-Fourier-Operations]].

## Why it matters

The spaces $A_\rho$ with $\rho\ge0$ are the Banach algebras of analytic functions on the circle that extend holomorphically to a strip of width $\rho$ with absolutely summable Fourier coefficients. Submultiplicativity is what makes powers and the exponential series converge ([[Wiener-Algebra-Exponential-Bound]]) and lets one solve nonlinear analytic equations by series.

## Proof idea

Since $|k|\le|j|+|k-j|$ for $\rho\ge0$, $|(a*b)_k|e^{\rho|k|}\le\sum_j|a_j|e^{\rho|j|}\,|b_{k-j}|e^{\rho|k-j|}$. Summing over $k$ and using the bijection $(k,j)\mapsto(j,k-j)$ of $\mathbb Z^2$ gives the product of the two sums, by Fubini for nonnegative summable families.

## Fidelity

The weight is $e^{\rho|k|}$ with $\rho\ge0$ required only for the convolution estimate. No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author. The Lean statement assumes summability explicitly, as described above, because the norm is a sum that equals zero when it is not summable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra`

**Lean:** `AnalysisBase.FunctionalAnalysis.wienerSummable_conv`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.wienerSummable_conv {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
  (ha : AnalysisBase.FunctionalAnalysis.WienerSummable ρ a)
  (hb : AnalysisBase.FunctionalAnalysis.WienerSummable ρ b) :
  AnalysisBase.FunctionalAnalysis.WienerSummable ρ (AnalysisBase.FunctionalAnalysis.convFourier a b)
```

**Proof record:** [[Wiener-Algebra-Convolution-Bound.proof]]

## Lean dependencies

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Norm]]
<!-- generated:end -->
