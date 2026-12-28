---
type: "theorem"
title: "Self-Adjointness Criterion for Hilbert-Schmidt Integral Operators"
summary: "A Hilbert-Schmidt integral operator on L^2(X, mu) is self-adjoint if and only if its kernel K satisfies K(x, y) = conj(K(y, x)) almost everywhere on X x X."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "integral-operators", "adjoints"]
aliases: ["Friedman Section 6.9 Self-Adjoint Kernel"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isSelfAdjoint_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ be a $\sigma$-finite measure space, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $K \in L^2(X \times X, \mu \times \mu)$. Then the [[Hilbert-Schmidt-Integral-Operator]] $T : L^2(X, \mu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$ associated with $K$ is self-adjoint if and only if

$$K(x, y) = \overline{K(y, x)} \qquad \text{for } (\mu \times \mu)\text{-almost every } (x, y) \in X \times X.$$

## Why it matters

Characterizes self-adjointness of integral operators directly in terms of Hermitian symmetry of their kernels, which is the hypothesis needed for the Hilbert–Schmidt spectral expansion theorem.

## Proof idea

By Fubini's theorem on the $\sigma$-finite product space, the Hilbert-space adjoint $T^\dagger$ is the integral operator with conjugate-transposed kernel $K^*(x, y) = \overline{K(y, x)}$ (`adjoint_hilbertSchmidtOperator`). Since the map $K \mapsto T_K$ is injective on $L^2(\mu \times \mu)$ (testing against products of indicator functions of finite-measure sets), $T^\dagger = T$ holds if and only if $K = K^*$ $(\mu \times \mu)$-almost everywhere.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Section 6.9, printed p. 238 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), formulated modulo $(\mu \times \mu)$-null sets on any $\sigma$-finite measure space over `[RCLike 𝕜]`. The challenge `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator` states the target independently. Vacuity check: holds for every `K` with `MemLp K 2 (μ.prod μ)`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtOperator`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isSelfAdjoint_iff`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isSelfAdjoint_iff.{u_1, u_2} {X : Type u_1}
  {𝕜 : Type u_2} [MeasurableSpace X] [RCLike 𝕜] (μ : MeasureTheory.Measure X)
  [MeasureTheory.SigmaFinite μ] (K : X × X → 𝕜) (hK : MeasureTheory.MemLp K 2 (μ.prod μ)) :
  IsSelfAdjoint (AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator μ μ K hK) ↔
    K =ᵐ[μ.prod μ] fun p => (starRingEnd 𝕜) (K p.swap)
```

**Proof record:** [[Hilbert-Schmidt-Kernel-Self-Adjoint.proof]]

## Lean dependencies

- [[Hilbert-Schmidt-Integral-Operator]]
<!-- generated:end -->
