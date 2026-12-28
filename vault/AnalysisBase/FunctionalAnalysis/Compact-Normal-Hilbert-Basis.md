---
type: "theorem"
title: "Spectral decomposition of a compact normal operator on a separable complex Hilbert space"
summary: "Every compact normal continuous linear operator on a separable complex Hilbert space admits a countable Hilbert basis consisting of eigenvectors."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactNormal"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a separable complex Hilbert space and let $T : H \to H$ be a compact continuous $\mathbb{C}$-linear operator that is normal, meaning $T^* T = T T^*$, where $T^*$ denotes the Hilbert-space adjoint of $T$. There exist a countable index type $I$ and a Hilbert basis $(b_i)_{i \in I}$ of $H$ over $\mathbb{C}$ such that for every $i \in I$, there exists $\mu \in \mathbb{C}$ satisfying $T b_i = \mu b_i$.

## Why it matters

Extending the Hilbert--Schmidt spectral theorem from self-adjoint to normal compact operators diagonalizes compact unitary, skew-adjoint, and translation-invariant convolution or resolvent operators on $L^2(\mathbb{T}^d; \mathbb{C})$, where eigenvalues are genuinely complex.

## Proof idea

For a normal operator $T$, eigenvectors for $\mu$ are eigenvectors of $T^*$ for $\overline{\mu}$, so distinct eigenspaces are mutually orthogonal and their closed sum's orthogonal complement $F^\perp$ is invariant under both $T$ and $T^*$. The restriction $T_0 = T|_{F^\perp}$ is compact and normal with no nonzero eigenvalue, hence $\sigma(T_0) \subseteq \{0\}$ by Fredholm theory; since the spectral radius of a normal operator equals its operator norm, $T_0 = 0$, giving $F^\perp \subseteq \ker T \subseteq F$ and thus $F^\perp = \{0\}$. Combining Hilbert bases of all eigenspaces yields a Hilbert basis of eigenvectors, whose index type is countable by separability of $H$.

## Fidelity

Brezis (2011), Proposition 11.36, printed p. 369. Compactness is Mathlib's `IsCompactOperator T`, normality is `ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T`, and the basis is a `HilbertBasis ι ℂ H` with `ι` in the same universe `u` as `H` and `[Countable ι]`. The module also proves `exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal`, which drops `[TopologicalSpace.SeparableSpace H]` and countability of `ι`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactNormal`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors`, in `AnalysisBase.FunctionalAnalysis.CompactNormal`

```lean
AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors.{u} {H : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H} (hT : IsCompactOperator ⇑T)
  (hn : ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T) :
  ∃ ι, ∃ (_ : Countable ι), ∃ b, ∀ (i : ι), ∃ μ, T (b i) = μ • b i
```

**Proof record:** [[Compact-Normal-Hilbert-Basis.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
