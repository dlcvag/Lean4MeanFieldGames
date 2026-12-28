---
type: "theorem"
title: "Invertibility and positivity of the inverse of a monotone matrix"
summary: "Under the row-sum margin hypotheses A is invertible, x -> Ax is bijective, and the inverse has nonnegative entries."
tags: ["numerics", "finite-differences", "monotone-schemes", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.zMatrix_mulVec_bijective", "NumericsBase.Schemes.zMatrix_isUnit_and_inv_nonneg"]
challenge: "Challenges.NumericsBase.Schemes.MonotoneMatrix"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Under the hypotheses of [[Zmatrix-Comparison-Principle]], the map $x\mapsto Ax$ of $\mathbb R^\iota$ is bijective, $A$ is invertible, and every entry of $A^{-1}$ is nonnegative.

## Why it matters

It makes each implicit step of a monotone scheme solvable and shows that its solution depends monotonically on the data, so the scheme is a monotone operator.

## Proof idea

The comparison principle gives injectivity of $x\mapsto Ax$, hence invertibility by `Matrix.mulVec_injective_iff_isUnit`. For the sign, $x=A^{-1}e_j$ satisfies $Ax=e_j\ge0=A0$, so $x\ge0$ by comparison, and $x_i=(A^{-1})_{ij}$.

## Fidelity

A project lemma, adapted from the author's formalization of a paper on finite difference methods for a heterogeneous agent model. The index type is a finite type with decidable equality and the matrix is real; `δ > 0` is a hypothesis, since for `δ = 0` the comparison principle fails (the matrix of the one-dimensional Neumann Laplacian has zero row sums and is singular).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.MonotoneMatrix`

**Lean:** `NumericsBase.Schemes.zMatrix_mulVec_bijective`, in `NumericsBase.Schemes.MonotoneMatrix`

```lean
NumericsBase.Schemes.zMatrix_mulVec_bijective.{u_1} {ι : Type u_1} [Fintype ι] (A : Matrix ι ι ℝ)
  {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ (k j : ι), j ≠ k → A k j ≤ 0) (hrow : ∀ (k : ι), δ ≤ ∑ j, A k j) :
  Function.Bijective A.mulVec
```

**Proof record:** [[Zmatrix-Invertible-Inverse-Nonneg.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
