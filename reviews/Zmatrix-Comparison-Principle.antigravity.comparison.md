Verdict: PASS

## Source reconstruction (`project-lemma`)

`Zmatrix-Comparison-Principle` (`vault/NumericsBase/Schemes/Zmatrix-Comparison-Principle.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Base comparison (`zMatrix_le_of_mulVec_le`):** Set $z = x - y$. By linearity, $(A z)_k = (A x)_k - (A y)_k \le 0$ for all $k \in \iota$. If $\iota$ is empty, $x \le y$ holds vacuously. Otherwise, `Fintype ι` guarantees a maximizer $k_0 \in \iota$ of $z$ with $M = z_{k_0} = \max_k z_k$. Assume for contradiction that $M > 0$. For $j = k_0$, $A_{k_0 k_0} z_{k_0} = A_{k_0 k_0} M$; for $j \ne k_0$, `hoff` gives $A_{k_0 j} \le 0$ and $z_j \le M$, so $A_{k_0 j} z_j \ge A_{k_0 j} M$. Summing over $j$ and using `hrow` and `hδ` yields
$$0 \ge (A z)_{k_0} = \sum_{j} A_{k_0 j} z_j \ge M \sum_{j} A_{k_0 j} \ge M \delta > 0,$$
a contradiction. Thus $z_k \le M \le 0$, i.e., $x_k \le y_k$ for all $k \in \iota$.
2. **Diagonal-shift version (`zMatrix_add_diagonal_le_of_mulVec_le`):** Let $B = A + \operatorname{diag}(d)$. For $j \ne k$, $B_{kj} = A_{kj} \le 0$; for each $k$, `hd` gives $\sum_j B_{kj} = (\sum_j A_{kj}) + d_k \ge \delta + 0 = \delta > 0$. Applying `zMatrix_le_of_mulVec_le` to $B$ gives $x \le y$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/NumericsBase/Schemes/Zmatrix-Comparison-Principle.md`):** States the discrete comparison principle for strictly diagonally-dominant-by-rows $Z$-matrices (`A k j ≤ 0` off-diagonal, row sums `≥ δ > 0`) and its extension to `A + diag d` with `d ≥ 0`.
- **Challenge (`Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:18-28`):** Declares `NumericsBase.Schemes.zMatrix_le_of_mulVec_le` and `NumericsBase.Schemes.zMatrix_add_diagonal_le_of_mulVec_le`.
- **Match:** Exact match between note and both challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\iota = \mathrm{Fin}\, 2$, $A = I$, $\delta = 1$, $d = 0$, $x = (0, 0)$, $y = (1, 1)$; also holds vacuously when $\iota$ is empty.
- **Junk values:** No division, limits, or arbitrary representatives appear; `Fintype` gives finite matrix multiplication and row sums canonically.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ι : Type*}` | typing | Index type in `zMatrix_le_of_mulVec_le` and `zMatrix_add_diagonal_le_of_mulVec_le`. |
| `[Fintype ι]` | typing | Finiteness of `ι` for matrix-vector product and row sums. |
| `[DecidableEq ι]` | typing | Decidable equality needed to define `Matrix.diagonal d` in `zMatrix_add_diagonal_le_of_mulVec_le`. |
| `(A : Matrix ι ι ℝ)` | ruled (plan.md section 7) | Square matrix in the `project-lemma` comparison principle. |
| `{δ : ℝ}` | ruled (plan.md section 7) | Strictly positive row-sum lower bound. |
| `(hδ : 0 < δ)` | ruled (plan.md section 7) | Strict positivity of `δ` preventing zero-row counterexamples. |
| `(hoff : ∀ k j, j ≠ k → A k j ≤ 0)` | ruled (plan.md section 7) | Nonpositive off-diagonal entries ($Z$-matrix condition). |
| `(hrow : ∀ k, δ ≤ ∑ j, A k j)` | ruled (plan.md section 7) | Uniform positive row-sum dominance condition. |
| `{d : ι → ℝ}` | ruled (plan.md section 7) | Nonnegative diagonal perturbation in `zMatrix_add_diagonal_le_of_mulVec_le`. |
| `(hd : ∀ k, 0 ≤ d k)` | ruled (plan.md section 7) | Componentwise nonnegativity of `d`. |
| `{x y : ι → ℝ}` | ruled (plan.md section 7) | Vectors being compared componentwise. |
| `(h : A *ᵥ x ≤ A *ᵥ y)` | ruled (plan.md section 7) | Ordered image hypothesis in `zMatrix_le_of_mulVec_le`. |
| `(h : (A + Matrix.diagonal d) *ᵥ x ≤ (A + Matrix.diagonal d) *ᵥ y)` | ruled (plan.md section 7) | Ordered image hypothesis in `zMatrix_add_diagonal_le_of_mulVec_le`. |
