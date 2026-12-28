---
type: "definition"
title: "Hilbert-Schmidt Integral Operator"
summary: "The bounded linear integral operator from L^2(Y, nu) to L^2(X, mu) defined by a square-integrable kernel K in L^2(X x Y, mu x nu) over R or C."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "integral-operators", "definition"]
aliases: ["Friedman Problem 4.4.9", "Integral Operator with L^2 Kernel"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator", "AnalysisBase.FunctionalAnalysis.hilbertSchmidtLinearMap", "AnalysisBase.FunctionalAnalysis.hilbertSchmidtLinearMap_bound", "AnalysisBase.FunctionalAnalysis.l2_norm_sq_eq_integral_norm_sq", "AnalysisBase.FunctionalAnalysis.memLp_two_conj", "AnalysisBase.FunctionalAnalysis.section_integrable_and_inner", "AnalysisBase.FunctionalAnalysis.kernel_slice_memLp_ae", "AnalysisBase.FunctionalAnalysis.kernel_output_memLp_and_bound"]
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $K : X \times Y \to \mathbb{K}$ satisfy $K \in L^2(X \times Y, \mu \times \nu)$. The Hilbert–Schmidt integral operator associated with $K$ is the bounded $\mathbb{K}$-linear operator

$$T : L^2(Y, \nu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$$

characterized for every $f \in L^2(Y, \nu; \mathbb{K})$ by

$$(T f)(x) = \int_Y K(x, y) f(y) \, d\nu(y) \qquad \text{for } \mu\text{-almost every } x \in X,$$

where $y \mapsto K(x, y) f(y)$ is $\nu$-integrable for $\mu$-almost every $x \in X$, and satisfying $\|T\| \le \|K\|_{L^2(\mu \times \nu)}$.

## Why it matters

Provides a reusable bundled operator `hilbertSchmidtOperator μ ν K hK` over general $\sigma$-finite spaces and real or complex scalars, serving as the foundation for compactness, adjoint characterization, and the Hilbert–Schmidt eigenfunction expansion theorem.

## Proof idea

By Fubini–Tonelli, $y \mapsto K(x, y)$ belongs to $L^2(\nu)$ for $\mu$-a.e. $x$. Cauchy–Schwarz then yields $\nu$-integrability of $y \mapsto K(x, y) f(y)$ for $\mu$-a.e. $x$ and the pointwise square bound $\lvert (T f)(x) \rvert^2 \le \|f\|_{L^2(\nu)}^2 \int_Y \lvert K(x, y) \rvert^2 \, d\nu(y)$. Integrating in $x$ shows $T f \in L^2(\mu)$ with $\|T f\|_{L^2(\mu)} \le \|K\|_{L^2(\mu \times \nu)} \|f\|_{L^2(\nu)}$.

## Fidelity

Matches Friedman (1982), *Foundations of Modern Analysis*, Problem 4.4.9 (printed p. 138) and Section 6.9, eq. (6.9.1) (printed p. 237; key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), generalized to arbitrary $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$ over `[RCLike 𝕜]`. Companion theorem `hilbertSchmidtOperator_integrable_ae` is unblocked and included in `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`; On 23 November 2026 `hilbertSchmidtOperator` moved unchanged to `AnalysisBase.Spec.FunctionalAnalysis.HilbertSchmidtKernel`, together with the linear map `hilbertSchmidtLinearMap` it is built from and the lemmas that definition needs in order to elaborate (`l2_norm_sq_eq_integral_norm_sq`, `memLp_two_conj`, `section_integrable_and_inner`, `kernel_slice_memLp_ae`, `kernel_output_memLp_and_bound`, `hilbertSchmidtLinearMap_bound`), which were private helpers before; this note covers them. Vacuity check: `hilbertSchmidtOperator_integrable_ae` ensures the Bochner integral is non-vacuous $\mu$-almost everywhere.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator`, in `AnalysisBase.Spec.FunctionalAnalysis.HilbertSchmidtKernel`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {𝕜 : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜] (μ : MeasureTheory.Measure X)
  (ν : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
  (K : X × Y → 𝕜) (hK : MeasureTheory.MemLp K 2 (μ.prod ν)) :
  ↥(MeasureTheory.Lp 𝕜 2 ν) →L[𝕜] ↥(MeasureTheory.Lp 𝕜 2 μ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
