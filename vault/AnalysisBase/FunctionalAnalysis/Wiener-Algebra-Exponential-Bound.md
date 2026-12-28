---
type: "theorem"
title: "Exponential series in the analytic Wiener algebra"
summary: "For c in A_rho with rho nonnegative, the exponential series with respect to convolution lies in A_rho with norm at most exp of the norm of c."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.wienerSummable_expWiener", "AnalysisBase.FunctionalAnalysis.realFourier_expWiener", "AnalysisBase.FunctionalAnalysis.realFourier_convFourier"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

With $A_\rho$ as in [[Wiener-Algebra-Convolution-Bound]], let $c\in A_\rho$ with $\rho\ge0$. Let $c^{*0}=\delta_0$, where $\delta_0$ is the sequence equal to $1$ at $0$ and to $0$ elsewhere, let $c^{*(n+1)}=c*c^{*n}$ and set $(\exp^*c)_k=\sum_{n\ge0}\frac1{n!}(c^{*n})_k$. Then $\exp^*c\in A_\rho$ and $\|\exp^*c\|_\rho\le e^{\|c\|_\rho}$. Moreover if $c$ is Hermitian ($c_{-k}=\overline{c_k}$ for all $k$), so is $\exp^*c$, and the convolution of two Hermitian sequences is Hermitian.

The definitions are [[Wiener-Algebra-Norm]], [[Wiener-Algebra-Convolution]] and [[Wiener-Algebra-Fourier-Operations]].

## Why it matters

It shows that analytic functions of the circle with summable coefficients are closed under the exponential, which is needed to solve linear and nonlinear equations by series in the analytic scale.

## Proof idea

By [[Wiener-Algebra-Convolution-Bound]], $\|c^{*n}\|_\rho\le\|c\|_\rho^n$. Summing the nonnegative double series over $(n,k)$ and exchanging the order of summation gives $\|\exp^*c\|_\rho\le\sum_n\|c\|_\rho^n/n!=e^{\|c\|_\rho}$.

## Fidelity

No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author. The hypothesis $\rho\ge0$ is that of the convolution estimate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra`

**Lean:** `AnalysisBase.FunctionalAnalysis.wienerSummable_expWiener`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.wienerSummable_expWiener {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ}
  (hc : AnalysisBase.FunctionalAnalysis.WienerSummable ρ c) :
  AnalysisBase.FunctionalAnalysis.WienerSummable ρ (AnalysisBase.FunctionalAnalysis.expWiener c) ∧
    AnalysisBase.FunctionalAnalysis.wienerNorm ρ (AnalysisBase.FunctionalAnalysis.expWiener c) ≤
      Real.exp (AnalysisBase.FunctionalAnalysis.wienerNorm ρ c)
```

**Proof record:** [[Wiener-Algebra-Exponential-Bound.proof]]

## Lean dependencies

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]
<!-- generated:end -->
