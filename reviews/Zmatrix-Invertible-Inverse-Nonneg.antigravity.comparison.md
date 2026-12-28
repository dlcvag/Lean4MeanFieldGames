Verdict: PASS

## Source reconstruction (`project-lemma`)

`Zmatrix-Invertible-Inverse-Nonneg` (`vault/NumericsBase/Schemes/Zmatrix-Invertible-Inverse-Nonneg.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Bijectivity (`zMatrix_mulVec_bijective`):** By `zMatrix_le_of_mulVec_le`, if $A x = A y$, then both $A x \le A y$ and $A y \le A x$, giving $x \le y$ and $y \le x$, hence $x = y$. Thus the linear endomorphism `A.mulVecLin` on the finite-dimensional real vector space $\iota \to \mathbb{R}$ (`Fintype ι`) is injective. By finite-dimensional rank-nullity (`LinearMap.injective_iff_surjective`), an injective endomorphism on a finite-dimensional space is surjective, hence `Function.Bijective A.mulVec`.
2. **Invertibility and nonnegative inverse (`zMatrix_isUnit_and_inv_nonneg`):** Surjectivity of `A.mulVec` gives for each standard basis vector $e_j$ ($j \in \iota$) a unique vector $b_{\cdot, j}$ with $A b_{\cdot, j} = e_j$, forming a right inverse $B$ of $A$; by finite-dimensionality $B A = 1$ as well, so `IsUnit A` and `A⁻¹ = B` (in particular, if $\iota$ is empty, the unique $0 \times 0$ matrix satisfies `IsUnit A` and the entrywise condition holds vacuously). Finally, for each $j \in \iota$, $A(A^{-1} e_j) = e_j \ge 0 = A 0$, so `zMatrix_le_of_mulVec_le` implies $0 \le A^{-1} e_j$, i.e., $0 \le A^{-1}_{i j}$ for all $i, j \in \iota$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/NumericsBase/Schemes/Zmatrix-Invertible-Inverse-Nonneg.md`):** States that a matrix with nonpositive off-diagonal entries and row sums $\ge \delta > 0$ induces a bijection $x \mapsto A x$, is invertible, and has entrywise nonnegative inverse $A^{-1} \ge 0$.
- **Challenge (`Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:31-41`):** Declares `NumericsBase.Schemes.zMatrix_mulVec_bijective` and `NumericsBase.Schemes.zMatrix_isUnit_and_inv_nonneg`.
- **Match:** Exact match between note and both challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\iota = \mathrm{Fin}\, 2$, $A = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, $\delta = 1$; `A⁻¹` has entries $\ge 0$. Also holds for empty $\iota$.
- **Junk values:** `IsUnit A` rules out `Matrix.inv` nonsingular junk (`0` on singular matrices).
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ι : Type*}` | typing | Index type in `zMatrix_mulVec_bijective` and `zMatrix_isUnit_and_inv_nonneg`. |
| `[Fintype ι]` | typing | Finiteness of `ι` for finite-dimensional injectivity-implies-bijectivity and matrix inverse. |
| `[DecidableEq ι]` | typing | Decidable equality required for matrix identity and `A⁻¹` in `zMatrix_isUnit_and_inv_nonneg`. |
| `(A : Matrix ι ι ℝ)` | ruled (plan.md section 7) | Square matrix in the `project-lemma` solvability theorem. |
| `{δ : ℝ}` | ruled (plan.md section 7) | Strictly positive uniform row-sum lower bound. |
| `(hδ : 0 < δ)` | ruled (plan.md section 7) | Strict positivity preventing singular zero-row matrices. |
| `(hoff : ∀ k j, j ≠ k → A k j ≤ 0)` | ruled (plan.md section 7) | Nonpositive off-diagonal entries ($Z$-matrix sign condition). |
| `(hrow : ∀ k, δ ≤ ∑ j, A k j)` | ruled (plan.md section 7) | Uniform positive row-sum lower bound `δ`. |
