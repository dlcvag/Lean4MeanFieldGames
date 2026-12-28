---
type: "theorem"
title: "Hilbert Basis of Eigenvectors for Compact Self-Adjoint Operators"
summary: "Every separable real Hilbert space admits a countable Hilbert basis consisting of eigenvectors of any compact self-adjoint operator."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "compact-operators", "spectral-theory"]
aliases: ["Brezis Theorem 6.11", "Spectral Theorem for Compact Self-Adjoint Operators"]
lean: ["AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a separable real Hilbert space and let $T \in \mathcal{L}(H)$ be a compact self-adjoint operator. Then there exists a countable subset $w \subseteq H$ and a Hilbert basis $b : w \to H$ of $H$ (with $b(u) = u$ for all $u \in w$) such that every $u \in w$ is an eigenvector of $T$, i.e., for each $u \in w$ there exists $\mu \in \mathbb{R}$ such that $u$ is a nonzero vector with $T u = \mu u$.

## Why it matters

The Hilbert–Schmidt spectral theorem diagonalizes compact self-adjoint operators (such as inverse elliptic operators on bounded domains), providing orthonormal eigenbases for PDEs and Fourier-type expansions.

## Proof idea

Choose an orthonormal basis for each eigenspace $E_\mu = \ker(T - \mu I)$ (including $\mu = 0$) and take their union $w$. Eigenvectors for distinct eigenvalues are orthogonal because $T$ is self-adjoint, so $w$ is orthonormal (and countable by separability of $H$). Its closed linear span $F$ is $T$-invariant, so $F^\perp$ is also $T$-invariant; if $F^\perp \ne \{0\}$, Proposition 6.9 gives a nonzero spectral value of $T|_{F^\perp}$ (either $m$ or $M$), which by Theorem 6.8 is an eigenvalue of $T$ in $F^\perp$, a contradiction. Thus $F = H$ and $w$ is a Hilbert basis.

## Fidelity

This is Brezis (2011), Theorem 6.11, printed p. 167. Countability is stated as `w.Countable`, and eigenvectors use Mathlib's `Module.End.HasEigenvector`. Vacuity check: holds for any compact self-adjoint operator on any separable real Hilbert space (including $H = \{0\}$ with $w = \emptyset$, and $T = 0$ with any countable orthonormal basis).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact`

**Lean:** `AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

```lean
AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors.{u_1}
  {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (T : H →L[ℝ] H) (hT_compact : IsCompactOperator ⇑T)
  (hT_sa : IsSelfAdjoint T) :
  ∃ w b, w.Countable ∧ ⇑b = Subtype.val ∧ ∀ (u : ↑w), ∃ μ, Module.End.HasEigenvector (↑T) μ (b u)
```

**Proof record:** [[Compact-Self-Adjoint-Eigenbasis.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
