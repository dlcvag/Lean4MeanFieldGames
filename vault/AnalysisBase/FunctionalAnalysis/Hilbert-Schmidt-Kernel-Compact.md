---
type: "theorem"
title: "Compactness of Hilbert-Schmidt Integral Operators Between Sigma-Finite Spaces"
summary: "Every Hilbert-Schmidt integral operator between L^2 spaces of sigma-finite measure spaces over R or C is compact."
tags: ["analysis", "functional-analysis", "compact-operators", "integral-operators"]
aliases: ["Friedman Problem 5.1.4"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isCompactOperator"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $K \in L^2(X \times Y, \mu \times \nu)$. Then the [[Hilbert-Schmidt-Integral-Operator]] $T : L^2(Y, \nu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$ associated with $K$ is a compact operator.

## Why it matters

Establishes compactness of integral operators with square-integrable kernels between distinct $\sigma$-finite measure spaces over $\mathbb{R}$ or $\mathbb{C}$, enabling the Fredholm alternative and spectral theory for integral equations.

## Proof idea

Pick a Hilbert basis $(b_i)$ of $L^2(Y, \nu; \mathbb{K})$. By Parseval's identity applied to the conjugate slices $\overline{K(x, \cdot)}$ and Tonelli's theorem, $\sum_i \|T(b_i)\|^2 \le \|K\|_{L^2(\mu \times \nu)}^2 < \infty$. Truncating the basis expansion produces finite-rank operators converging to $T$ in operator norm, proving that $T$ is compact.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Problem 5.1.4 (printed p. 188) and Section 6.9 (printed p. 238; key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), generalized from bounded closed subsets of $\mathbb{R}^n$ to arbitrary $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$ over `[RCLike 𝕜]`. The challenge `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator` states the target independently. Vacuity check: holds for every `K` with `MemLp K 2 (μ.prod ν)`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isCompactOperator`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isCompactOperator.{u_1, u_2, u_3}
  {X : Type u_1} {Y : Type u_2} {𝕜 : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
  (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite μ]
  [MeasureTheory.SigmaFinite ν] (K : X × Y → 𝕜) (hK : MeasureTheory.MemLp K 2 (μ.prod ν)) :
  IsCompactOperator ⇑(AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator μ ν K hK)
```

**Proof record:** [[Hilbert-Schmidt-Kernel-Compact.proof]]

## Lean dependencies

- [[Hilbert-Schmidt-Integral-Operator]]
<!-- generated:end -->
