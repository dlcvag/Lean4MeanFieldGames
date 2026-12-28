---
type: "theorem"
title: "Compactness of Hilbert-Schmidt operators"
summary: "A bounded operator on a real Hilbert space for which the squared norms of the images of the vectors of some Hilbert basis are summable is a compact operator."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "compact-operators", "project-lemma"]
aliases: ["Hilbert-Schmidt operators are compact"]
lean: ["AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a real Hilbert space, let $\iota$ be an index set, and let $(b_i)_{i \in \iota}$ be a Hilbert basis of $H$, that is, an orthonormal family whose closed linear span is $H$. Let $T : H \to H$ be a bounded linear operator such that the family $\left(\|T b_i\|^2\right)_{i \in \iota}$ is summable, that is, $\sum_{i \in \iota} \|T b_i\|^2 < \infty$. Then $T$ is a compact operator: the image under $T$ of some neighborhood of $0$ in $H$ is relatively compact.

## Why it matters

This is the abstract compactness criterion behind [[Hilbert-Schmidt-Compact]]: once the integral operator with a square-integrable kernel is shown to have summable $\|T b_i\|^2$ for every Hilbert basis, its compactness follows from this result. It also shows that Hilbert–Schmidt operators on an abstract Hilbert space are compact.

## Proof idea

For each $i$ let $R_i$ be the rank-one operator $x \mapsto \langle b_i, x \rangle \, T b_i$. Then $R_i$ has norm $\|T b_i\|$, and since $\sum_i \|T b_i\|^2 < \infty$ only countably many $R_i$ are nonzero. For $x \in H$ we have $x = \sum_i \langle b_i, x \rangle b_i$, so $T x = \sum_i R_i x$ and, by the Cauchy–Schwarz inequality, the finite partial sums over finite sets $F \subseteq \iota$ converge to $T$ in operator norm, with error at most $\left(\sum_{i \notin F} \|T b_i\|^2\right)^{1/2}$. A limit in operator norm of finite-rank operators is compact, by [[Limit-Of-Finite-Rank-Is-Compact]].

## Fidelity

This is a companion result with no separate statement in a source we have checked: the compactness of Hilbert–Schmidt operators is part of the argument for Brezis, Theorem 6.12, which is covered by [[Hilbert-Schmidt-Compact]], so no source is listed here. Merging this result into that note as a second declaration would be the better long-term shape. The hypothesis is the summability, for one Hilbert basis, of $\|T b_i\|^2$, as in the usual definition of a Hilbert–Schmidt operator. The index set $\iota$ is arbitrary, possibly uncountable: summability of a nonnegative family forces all but countably many terms to vanish, and the Hilbert space is not assumed separable. The conclusion is Mathlib's `IsCompactOperator`.

Vacuity check: the hypotheses can be satisfied, for example by any finite-rank bounded operator and any Hilbert basis of a finite-dimensional space (a finite sum is summable), and by the operators of [[Hilbert-Schmidt-Compact]]. The hypothesis "summable" is about a family of nonnegative real numbers, so it is the genuine convergence statement and does not default to a junk value. The conclusion `IsCompactOperator` is a predicate and not a partial function, so no default value makes it empty. No project-specific definition enters the statement.

No source prints this result; it is a project lemma. The book cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact`

**Lean:** `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

```lean
AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis.{u_1, u_2}
  {H : Type u_1} {ι : Type u_2} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (h_sum : Summable fun i => ‖T (b i)‖ ^ 2) :
  IsCompactOperator ⇑T
```

**Proof record:** [[Hilbert-Schmidt-Abstract-Compact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
