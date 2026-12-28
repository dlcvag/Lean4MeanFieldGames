---
type: "theorem"
title: "Closable operators over the reals: least closed extension and sequential criterion"
summary: "A partially defined linear operator is closable if and only if it admits a smallest closed linear extension, and if and only if $u_n \\to 0$ and $T u_n \\to y$ imply $y = 0$."
tags: ["analysis", "functional-analysis", "unbounded-operators"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension", "AnalysisBase.FunctionalAnalysis.isClosable_iff_tendsto_eq_zero"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.UnboundedAdjoint"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ and $F$ be real normed spaces and let $T : D(T) \subseteq E \to F$ be a partially defined linear operator. Then:

1. $T$ is closable (the closure of $G(T)$ in $E \times F$ is the graph of a partially defined linear operator) if and only if there exists a closed linear extension $S$ of $T$ that is contained in every closed linear extension $S'$ of $T$;
2. $T$ is closable if and only if for every sequence $(u_n)_{n \in \mathbb{N}}$ in $D(T)$ and every $y \in F$, convergence $u_n \to 0$ in $E$ and $T u_n \to y$ in $F$ imply $y = 0$.

## Why it matters

Provides the standard sequential test for closability of unbounded differential operators (such as classical gradients or Laplacians on smooth test functions) and bridges Mathlib's `LinearPMap.IsClosable` with the textbook smallest-closed-extension definition.

## Proof idea

For (1), Mathlib's `T.closure` is the smallest closed extension when `T.IsClosable`, and conversely any closed extension implies closability (`LinearPMap.isClosable_iff_exists_closed_extension`). For (2), the product norm topology on $E \times F$ is metrizable, so $(0, y) \in \overline{G(T)}$ if and only if there is a sequence $(u_n, T u_n) \to (0, y)$; single-valuedness of $\overline{G(T)}$ is equivalent to $(0, y) \in \overline{G(T)} \implies y = 0$.

## Fidelity

Restricted case: the source's theorem is not limited to real scalars, while the Lean proves only the case of real normed spaces, so this note proves less than the source states.

This is Friedman, *Foundations of Modern Analysis* (1982), Section 4.7, Definition 4.7.2 and Theorem 4.7.1, printed p. 145 (`friedmanFoundationsModernAnalysis1982`, currently in `bibliography/proposed.bib` and not yet in the canonical bibliography, so `sources` is left empty). Completeness of $E$ and $F$ is omitted because only metrizability of $E \times F$ is used.

Vacuity check: elements of $D(T)$ are typed as `u : ℕ → T.domain`, avoiding out-of-domain evaluation; satisfied by every bounded or closed linear operator.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

**Lean:** `AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

```lean
AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (T : E →ₗ.[ℝ] F) :
  T.IsClosable ↔ ∃ S, S.IsClosed ∧ T ≤ S ∧ ∀ (S' : E →ₗ.[ℝ] F), S'.IsClosed → T ≤ S' → S ≤ S'
```

**Proof record:** [[Closable-Operator-Sequential-Criterion.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
