---
type: "theorem"
title: "Cauchy estimate for the derivative multiplier on the analytic Wiener scale"
summary: "The multiplier 2 pi i k maps A_{rho prime} to A_rho for rho less than rho prime, with norm at most 2 pi over e(rho prime minus rho)."
tags: ["analysis", "fourier", "wiener-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.wienerSummable_diffFourier", "AnalysisBase.FunctionalAnalysis.wienerNorm_diffFourier_le", "AnalysisBase.FunctionalAnalysis.realFourier_diffFourier"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

With $A_\rho$ and $\|\cdot\|_\rho$ as in [[Wiener-Algebra-Convolution-Bound]], let $(Dc)_k=2\pi i\,k\,c_k$. If $\rho<\rho'$ and $c\in A_{\rho'}$, then $Dc\in A_\rho$ and
$$\|Dc\|_\rho\le\frac{2\pi}{e(\rho'-\rho)}\|c\|_{\rho'}.$$
Moreover, if $c$ is Hermitian, meaning $c_{-k}=\overline{c_k}$ for all $k$, then so is $Dc$.

The definitions are [[Wiener-Algebra-Norm]], [[Wiener-Algebra-Convolution]] and [[Wiener-Algebra-Fourier-Operations]].

## Why it matters

This is the Cauchy estimate for the derivative of an analytic function, which loses an amount of the strip width and is the basic estimate of Cauchy-Kovalevskaya type arguments.

## Proof idea

For $x\ge0$ and $\delta>0$, $xe^{-\delta x}\le(e\delta)^{-1}$. Apply it with $x=|k|$ and $\delta=\rho'-\rho$ to the weight $e^{\rho|k|}=e^{-(\rho'-\rho)|k|}e^{\rho'|k|}$.

## Fidelity

No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author. The strict inequality $\rho<\rho'$ is needed for the constant to be finite; the Hermitian condition is exactly as stated.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WienerAlgebra`

**Lean:** `AnalysisBase.FunctionalAnalysis.wienerSummable_diffFourier`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

```lean
AnalysisBase.FunctionalAnalysis.wienerSummable_diffFourier {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ}
  (hc : AnalysisBase.FunctionalAnalysis.WienerSummable ρ' c) :
  AnalysisBase.FunctionalAnalysis.WienerSummable ρ (AnalysisBase.FunctionalAnalysis.diffFourier c)
```

**Proof record:** [[Wiener-Algebra-Derivative-Estimate.proof]]

## Lean dependencies

- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]
<!-- generated:end -->
