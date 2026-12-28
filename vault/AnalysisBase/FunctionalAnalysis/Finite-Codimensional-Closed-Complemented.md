---
type: "theorem"
title: "Topological Complement of a Finite-Codimensional Closed Subspace inside a Dense Subspace"
summary: "Every closed subspace of finite codimension in a real Banach space admits a finite-dimensional topological complement contained in any prescribed dense subspace."
tags: ["analysis", "functional-analysis", "banach-spaces", "complemented-subspaces"]
aliases: ["Brezis Proposition 11.6"]
lean: ["AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, let $M \subseteq E$ be a closed linear subspace of finite codimension ($\dim_{\mathbb{R}}(E / M) < \infty$), and let $D \subseteq E$ be a dense linear subspace. Then there exists a finite-dimensional linear subspace $X \subseteq D$ such that $X$ is a topological complement of $M$ in $E$ and $\dim_{\mathbb{R}}(X) = \dim_{\mathbb{R}}(E / M)$.

## Why it matters

In PDE and functional analysis, this lets one choose a finite-dimensional complement to a finite-codimensional closed subspace (such as the range of a Fredholm operator) spanned by smooth or regular elements from a dense subspace $D$.

## Proof idea

By strong induction on $n = \dim(E / M)$: if $M = E$, take $X = \{0\}$. Otherwise, since $M$ is closed and proper while $D$ is dense, there exists $x_1 \in D \setminus M$. Adding $\mathbb{R} x_1$ to $M$ gives a closed subspace $M_1 = M + \mathbb{R} x_1$ with strictly smaller codimension. Applying the induction hypothesis to $M_1$ yields a complement $X' \subseteq D$ of $M_1$, and $X = \mathbb{R} x_1 + X' \subseteq D$ is a finite-dimensional algebraic—and hence topological—complement of $M$.

## Fidelity

This is Brezis (2011), Proposition 11.6, printed pp. 351–352. Finite codimension is `[FiniteDimensional ℝ (E ⧸ M)]` and topological complementation is `Submodule.IsTopCompl M X`. Vacuity check: holds for any closed finite-codimensional subspace $M$ and dense subspace $D$ (e.g., $D = E$) of a real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension`

**Lean:** `AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

```lean
AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (M D : Submodule ℝ E)
  (hM : IsClosed ↑M) [FiniteDimensional ℝ (E ⧸ M)] (hD : Dense ↑D) :
  ∃ X ≤ D,
    FiniteDimensional ℝ ↥X ∧
      Submodule.IsTopCompl M X ∧ Module.finrank ℝ ↥X = Module.finrank ℝ (E ⧸ M)
```

**Proof record:** [[Finite-Codimensional-Closed-Complemented.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
