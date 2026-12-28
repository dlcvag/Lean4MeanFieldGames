---
type: "theorem"
title: "Supremum-norm stability of a monotone matrix"
summary: "Under the row-sum margin hypotheses, the sup norm of x is at most the sup norm of Ax divided by delta."
tags: ["numerics", "finite-differences", "monotone-schemes", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.zMatrix_norm_le_inv_mul_norm_mulVec"]
challenge: "Challenges.NumericsBase.Schemes.MonotoneMatrix"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Under the hypotheses of [[Zmatrix-Comparison-Principle]], $\|x\|_\infty\le\delta^{-1}\|Ax\|_\infty$ for every $x\in\mathbb R^\iota$, where $\|\cdot\|_\infty$ is the supremum norm.

## Why it matters

It is the discrete stability estimate of a monotone scheme, uniform in the mesh since $\delta$ does not depend on it, and so bounds the inverse in $\ell^\infty$ by $\delta^{-1}$.

## Proof idea

With $c=\|Ax\|_\infty$, the constant vector $\delta^{-1}c$ has $A(\delta^{-1}c)\ge c\ge\pm(Ax)_k$ since row sums are at least $\delta$. Comparison applied to $x$ and to $-x$ gives $|x_k|\le\delta^{-1}c$.

## Fidelity

A project lemma, adapted from the author's formalization of a paper on finite difference methods for a heterogeneous agent model. The index type is a finite type with decidable equality and the matrix is real; `δ > 0` is a hypothesis, since for `δ = 0` the comparison principle fails (the matrix of the one-dimensional Neumann Laplacian has zero row sums and is singular).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.MonotoneMatrix`

**Lean:** `NumericsBase.Schemes.zMatrix_norm_le_inv_mul_norm_mulVec`, in `NumericsBase.Schemes.MonotoneMatrix`

```lean
NumericsBase.Schemes.zMatrix_norm_le_inv_mul_norm_mulVec.{u_1} {ι : Type u_1} [Fintype ι]
  (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ (k j : ι), j ≠ k → A k j ≤ 0)
  (hrow : ∀ (k : ι), δ ≤ ∑ j, A k j) (x : ι → ℝ) : ‖x‖ ≤ δ⁻¹ * ‖A.mulVec x‖
```

**Proof record:** [[Zmatrix-Sup-Norm-Stability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
