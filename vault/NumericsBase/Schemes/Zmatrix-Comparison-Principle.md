---
type: "theorem"
title: "Comparison principle for a monotone matrix with a row-sum margin"
summary: "If off-diagonal entries are nonpositive and row sums are at least delta > 0, then Ax <= Ay implies x <= y, also after adding a nonnegative diagonal."
tags: ["numerics", "finite-differences", "monotone-schemes", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.zMatrix_le_of_mulVec_le", "NumericsBase.Schemes.zMatrix_add_diagonal_le_of_mulVec_le"]
challenge: "Challenges.NumericsBase.Schemes.MonotoneMatrix"
task: "SCHEMES-ZMATRIX-COMPARISON"
sources: []
authored_by: ["claude"]
---

## Statement

Let $\iota$ be a finite index type and $A\in\mathbb R^{\iota\times\iota}$ with $A_{kj}\le0$ for $j\ne k$ and $\sum_jA_{kj}\ge\delta>0$ for every $k$. If $Ax\le Ay$ componentwise, then $x\le y$ componentwise. The same holds for $A+\operatorname{diag}(d)$ with $d\ge0$.

## Why it matters

It is the discrete comparison (maximum) principle of monotone schemes: the upwind scheme for a discounted control problem has such a matrix, with $\delta$ the discount. It gives the invertibility and positivity of the inverse of [[Zmatrix-Invertible-Inverse-Nonneg]]. Compare the monotone schemes of [[Upwind-Scheme-Monotone]].

## Proof idea

Put $w=x-y$ and take a maximum point $k$ of $w$. Since $A_{kj}\le0$ and $w_j-w_k\le0$ for $j\ne k$, $(Aw)_k\ge w_k\sum_jA_{kj}\ge\delta w_k$. If $w_k>0$ this contradicts $(Aw)_k\le0$. Adding $d\ge0$ to the diagonal keeps the off-diagonal signs and raises the row sums.

## Fidelity

A project lemma, adapted from the author's formalization of a paper on finite difference methods for a heterogeneous agent model. The index type is a finite type with decidable equality and the matrix is real; `δ > 0` is a hypothesis, since for `δ = 0` the comparison principle fails (the matrix of the one-dimensional Neumann Laplacian has zero row sums and is singular).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.MonotoneMatrix`

**Lean:** `NumericsBase.Schemes.zMatrix_le_of_mulVec_le`, in `NumericsBase.Schemes.MonotoneMatrix`

```lean
NumericsBase.Schemes.zMatrix_le_of_mulVec_le.{u_1} {ι : Type u_1} [Fintype ι] (A : Matrix ι ι ℝ)
  {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ (k j : ι), j ≠ k → A k j ≤ 0) (hrow : ∀ (k : ι), δ ≤ ∑ j, A k j)
  {x y : ι → ℝ} (h : A.mulVec x ≤ A.mulVec y) : x ≤ y
```

**Proof record:** [[Zmatrix-Comparison-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
