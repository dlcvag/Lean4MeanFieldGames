---
type: "theorem"
title: "The conjugate-transposed kernel is square-integrable"
summary: "If K is in L^2 of a product of sigma-finite spaces, then the conjugate-transposed kernel (y, x) -> conj K(x, y) is in L^2 of the swapped product."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "integral-operators", "project-lemma"]
aliases: ["Conjugate-transposed Hilbert-Schmidt kernel"]
lean: ["AnalysisBase.FunctionalAnalysis.memLp_conj_swap"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $K : X \times Y \to \mathbb{K}$ satisfy $K \in L^2(X \times Y, \mu \times \nu)$. Then the function $K^* : Y \times X \to \mathbb{K}$, $K^*(y, x) = \overline{K(x, y)}$, belongs to $L^2(Y \times X, \nu \times \mu)$.

## Why it matters

It shows that the conjugate-transposed kernel again defines a [[Hilbert-Schmidt-Integral-Operator]], from $L^2(X, \mu)$ to $L^2(Y, \nu)$. This operator is the adjoint of the operator of $K$, which is used in [[Hilbert-Schmidt-Kernel-Self-Adjoint]].

## Proof idea

The map $(y, x) \mapsto (x, y)$ preserves the measure from $\nu \times \mu$ to $\mu \times \nu$, so $(y, x) \mapsto K(x, y)$ is in $L^2(\nu \times \mu)$. Complex conjugation preserves the pointwise modulus, hence preserves membership in $L^2$.

## Fidelity

This is a companion result with no separate statement in a source we have checked, so no source is listed. The Lean statement has the measure-theoretic content only: $\mathcal{L}^2$-membership, with no almost-everywhere equivalence class involved. The statement is for the scalar fields $\mathbb{R}$ and $\mathbb{C}$ through `RCLike`, where for $\mathbb{R}$ the conjugation is the identity.

Vacuity check: the hypothesis can be satisfied, for example by $K = 0$ and by any kernel in $L^2$ of the product of $\sigma$-finite spaces, and the conclusion is the predicate `MemLp ... 2`, not an integral, so no default value for a non-integrable function can make it hold trivially. The $\sigma$-finiteness of $\mu$ and $\nu$ is assumed, which makes the product measures $\mu \times \nu$ and $\nu \times \mu$ well defined and the swap measure-preserving. No project-specific definition enters the statement.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

**Lean:** `AnalysisBase.FunctionalAnalysis.memLp_conj_swap`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

```lean
AnalysisBase.FunctionalAnalysis.memLp_conj_swap.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {𝕜 : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜] (μ : MeasureTheory.Measure X)
  (ν : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
  {K : X × Y → 𝕜} (hK : MeasureTheory.MemLp K 2 (μ.prod ν)) :
  MeasureTheory.MemLp (fun p => (starRingEnd 𝕜) (K p.swap)) 2 (ν.prod μ)
```

**Proof record:** [[Hilbert-Schmidt-Kernel-Conjugate-Transpose.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
