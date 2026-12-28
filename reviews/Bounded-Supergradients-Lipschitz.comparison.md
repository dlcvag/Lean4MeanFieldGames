# Independent comparison for `Bounded-Supergradients-Lipschitz`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Lemma 1.33 (`chapter1-HJ.tex`, lines 1638–1641; Exercise 1.34, line 1657):
Let $n \in \mathbb{N}$, $C_1 \ge 0$, and $u \in C(\mathbb{R}^n)$ (not assumed bounded). If $|p| \le C_1$ for every $x \in \mathbb{R}^n$ and every $p \in D^+ u(x)$, then $u$ is globally Lipschitz on $\mathbb{R}^n$ with Lipschitz constant at most $C_1$, i.e. $|u(x) - u(y)| \le C_1 |x - y|$ for all $x, y \in \mathbb{R}^n$.

## Constants and witnesses

The Lipschitz constant in the conclusion `LipschitzWith C₁ u` is the exact constant `C₁` from the hypothesis `hbound` (with no dimensional factor or enlargement), matching Tran's Lemma 1.33 sharply.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Dimension $n$ of Euclidean space $\mathbb{R}^n$. |
| `{C₁ : ℝ≥0}` | source | Nonnegative upper bound $C_1 \ge 0$ on the norms of Fréchet supergradients (implicitly nonnegative in the source since supergradients exist for continuous $u$). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Real-valued function on $\mathbb{R}^n$ equipped with the Euclidean norm. |
| `(hu : Continuous u)` | source | Continuity of $u$ on $\mathbb{R}^n$ (not assumed bounded). |
| `(hbound : ∀ x p, IsSupergradient u x p → ‖p‖ ≤ (C₁ : ℝ))` | source | Uniform bound $|p| \le C_1$ for all $x \in \mathbb{R}^n$ and all $p \in D^+ u(x)$. |

## Note vs. Lean and Challenge check

The note's Statement, Proof idea, and Fidelity sections match `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` and `Challenges.AnalysisBase.Convex.SupergradientLipschitz` verbatim. `EuclideanSpace ℝ (Fin n)` uses the true Euclidean norm, `u` is not assumed bounded, and no vacuity or junk-value issues arise. No coherence warnings for this note.
