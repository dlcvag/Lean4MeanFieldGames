---
type: "theorem"
title: "Existence of a countable orthonormal basis in a separable Hilbert space"
summary: "Every separable real or complex Hilbert space admits an orthonormal family indexed by a subset of the natural numbers whose linear span is dense."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_countable_orthonormal_basis"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertBasisCountable"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let $H$ be a separable Hilbert space over $\mathbb{K}$. There exist a subset $S \subseteq \mathbb{N}$ and an indexed family $(e_n)_{n \in S}$ in $H$ such that $(e_n)_{n \in S}$ is orthonormal over $\mathbb{K}$—meaning $\|e_n\| = 1$ for all $n \in S$ and $\langle e_m, e_n \rangle = 0$ for all $m, n \in S$ with $m \neq n$—and the closure of the $\mathbb{K}$-linear span of $\{e_n : n \in S\}$ is all of $H$.

## Why it matters

Countable orthonormal bases turn separable Hilbert spaces into concrete sequence spaces, enabling Faedo--Galerkin approximations in separable Sobolev spaces and Fourier expansions on the torus.

## Proof idea

Zorn's lemma (Mathlib's `exists_hilbertBasis`) provides a Hilbert basis of $H$ indexed by a subset $w \subseteq H$. Distinct orthonormal vectors lie at distance $\sqrt{2} > 1$, so open balls of radius $1/2$ around elements of $w$ are pairwise disjoint; picking a point from a countable dense subset in each ball injects $w$ into a countable set, and thus into $\mathbb{N}$ with range $S \subseteq \mathbb{N}$.

## Fidelity

Brezis (2011), Theorem 5.11, printed p. 143 (a theorem of Chapter 5, where Hilbert spaces are real; the complex case is not stated in the book: Section 11.4, printed pp. 364–365, says only that the results of Chapter 5 apply to the underlying real space $H_\mathbb{R}$ of a complex Hilbert space, and Theorem 5.11 is not among its examples. The complex statement here is a project extension). Brezis defines an orthonormal basis on p. 143 for sequences $(e_n)_{n \ge 1}$, implicitly assuming $H$ is infinite-dimensional; indexing by a subset $S \subseteq \mathbb{N}$ handles both finite-dimensional and infinite-dimensional separable Hilbert spaces uniformly (including $H = \{0\}$ with $S = \emptyset$). The scalar field is Mathlib's `(𝕜 : Type*) [RCLike 𝕜]`, covering $\mathbb{R}$ and $\mathbb{C}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertBasisCountable`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_countable_orthonormal_basis`, in `AnalysisBase.FunctionalAnalysis.HilbertBasisCountable`

```lean
AnalysisBase.FunctionalAnalysis.exists_countable_orthonormal_basis.{u_1, u_2} (𝕜 : Type u_1)
  [RCLike 𝕜] {H : Type u_2} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] :
  ∃ S e, Orthonormal 𝕜 e ∧ (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤
```

**Proof record:** [[Hilbert-Basis-Countable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
