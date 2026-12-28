Verdict: PASS

## Source reconstruction (`project-lemma`)

`Zmatrix-Sup-Norm-Stability` (`vault/NumericsBase/Schemes/Zmatrix-Sup-Norm-Stability.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

If $\iota$ is empty, then $\lVert x \rVert = 0 = \delta^{-1} \lVert A x \rVert$. Otherwise set $M = \delta^{-1} \lVert A x \rVert \ge 0$ (where `‖·‖` on `ι → ℝ` is the supremum norm $\max_k \lvert \cdot \rvert$) and let $u : \iota \to \mathbb{R}$ be the constant vector $u_k = M$. Since `hrow` gives $\delta \le \sum_j A_{kj}$ for every $k \in \iota$ and $M \ge 0$,
$$(A u)_k = M \sum_{j} A_{k j} \ge M \delta = \lVert A x \rVert \ge \lvert (A x)_k \rvert,$$
where the final step cancels $\delta \cdot \delta^{-1} = 1$ using `hδ : 0 < δ`. Hence $-(A u) = A(-u) \le A x \le A u$ componentwise. Applying `zMatrix_le_of_mulVec_le` to both $A(-u) \le A x$ and $A x \le A u$ yields $-u \le x \le u$, i.e., $\lvert x_k \rvert \le M$ for all $k \in \iota$. Taking the supremum over $k$ gives $\lVert x \rVert \le \delta^{-1} \lVert A x \rVert$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/NumericsBase/Schemes/Zmatrix-Sup-Norm-Stability.md`):** States that for a matrix with nonpositive off-diagonal entries and row sums $\ge \delta > 0$, $\lVert x \rVert_\infty \le \delta^{-1} \lVert A x \rVert_\infty$.
- **Challenge (`Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:44-47`):** Declares `NumericsBase.Schemes.zMatrix_norm_le_inv_mul_norm_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0) (hrow : ∀ k, δ ≤ ∑ j, A k j) (x : ι → ℝ) : ‖x‖ ≤ δ⁻¹ * ‖A *ᵥ x‖`.
- **Match:** Exact match between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\iota = \mathrm{Fin}\, 2$, $A = I$, $\delta = 1$, $x = (1, -2)$ gives $2 \le 1 \cdot 2$; also holds for empty $\iota$ ($0 \le 0$).
- **Junk values:** Strict positivity `0 < δ` rules out `δ = 0` where `δ⁻¹ = 0` would give `0` by Lean division-by-zero junk.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ι : Type*}` | typing | Finite index type for `zMatrix_norm_le_inv_mul_norm_mulVec`. |
| `[Fintype ι]` | typing | Finiteness of `ι` for matrix-vector product, row sums, and supremum norm. |
| `(A : Matrix ι ι ℝ)` | ruled (plan.md section 7) | Square matrix in the `project-lemma` stability bound. |
| `{δ : ℝ}` | ruled (plan.md section 7) | Strictly positive uniform row-sum lower bound. |
| `(hδ : 0 < δ)` | ruled (plan.md section 7) | Strict positivity excluding `δ⁻¹ = 0` division-by-zero junk. |
| `(hoff : ∀ k j, j ≠ k → A k j ≤ 0)` | ruled (plan.md section 7) | Nonpositive off-diagonal entries ($Z$-matrix sign condition). |
| `(hrow : ∀ k, δ ≤ ∑ j, A k j)` | ruled (plan.md section 7) | Uniform row-sum dominance constant `δ`. |
| `(x : ι → ℝ)` | ruled (plan.md section 7) | Vector whose supremum norm is bounded by $\delta^{-1} \lVert A x \rVert$. |
