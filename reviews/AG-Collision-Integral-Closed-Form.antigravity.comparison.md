# Fidelity Audit: `AG-Collision-Integral-Closed-Form`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.collisionIntegral_closedForm` (`MainTheorems.lean:371-378`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the four previously audited targets verbatim as one conjunction with no change in hypotheses or conclusions.
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Proposition 3.2 (`prop:collision_integral`, lines 510–577), with §2 conventions $a^- := \max\{-a, 0\}$ (line 384) and $e(\theta) := (\cos\theta, \sin\theta)$ (line 391).

- **Explicit premises:**
  - $A$ is a real symmetric $2 \times 2$ matrix.
  - $I(A) := \int_0^{2\pi} (e(\theta)^\top A e(\theta))^- \, d\theta$.
  - $\lambda_1, \lambda_2 \in \mathbb{R}$ are the eigenvalues of $A$, labeled so that $\lambda_1 \ge \lambda_2$.
- **Conclusions:**
  1. $I(A)$ depends only on $(\lambda_1, \lambda_2)$.
  2. If $\lambda_1 \ge \lambda_2 \ge 0$, then $I(A) = 0$.
  3. If $0 \ge \lambda_1 \ge \lambda_2$, then $I(A) = -\pi(\lambda_1 + \lambda_2)$.
  4. If $\lambda_1 > 0 > \lambda_2$, then
     $$I(A) = 2\sqrt{-\lambda_1 \lambda_2} - (\lambda_1 + \lambda_2)\arccos\left(\frac{\lambda_1 + \lambda_2}{\lambda_1 - \lambda_2}\right).$$

## 2. Table of binders and hypotheses

The note now names the single headline theorem `CrowdCollision.collisionIntegral_closedForm` (`MainTheorems.lean:371-378`), which is the exact conjunction of the four former targets (`collisionIntegral_eq_of_charpoly_eq`, `collisionIntegral_eq_zero_of_nonneg`, `collisionIntegral_eq_of_nonpos`, `collisionIntegral_eq_of_neg_of_pos`), using `CrowdCollision.collisionIntegral` (defined as `∫ θ in (0 : ℝ)..2 * π, max (-(unitVec θ ⬝ᵥ (A *ᵥ unitVec θ))) 0`) and Mathlib's `Matrix.IsSymm` and `Matrix.charpoly`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{A B : Matrix (Fin 2) (Fin 2) ℝ}` (`collisionIntegral_eq_of_charpoly_eq`) | `source` | Real $2 \times 2$ matrices (Proposition 3.2, line 511). |
| `(hA : A.IsSymm)`, `(hB : B.IsSymm)` (`collisionIntegral_eq_of_charpoly_eq`) | `source` | Symmetry of $A$ and $B$ (Proposition 3.2, line 511). |
| `(h : A.charpoly = B.charpoly)` (`collisionIntegral_eq_of_charpoly_eq`) | `source` | Equality of eigenvalues $(\lambda_1, \lambda_2)$ expressed via equality of characteristic polynomials (Proposition 3.2, line 516). |
| `{A : Matrix (Fin 2) (Fin 2) ℝ}` (`_zero_of_nonneg`, `_of_nonpos`, `_of_neg_of_pos`) | `source` | Real $2 \times 2$ matrix (Proposition 3.2, line 511). |
| `(hA : A.IsSymm)` (`_zero_of_nonneg`, `_of_nonpos`, `_of_neg_of_pos`) | `source` | Symmetry of $A$ (Proposition 3.2, line 511). |
| `{l₁ l₂ : ℝ}` (`_zero_of_nonneg`, `_of_nonpos`, `_of_neg_of_pos`) | `source` | Eigenvalues $\lambda_1, \lambda_2$ of $A$ (Proposition 3.2, line 515). |
| `(hl : l₂ ≤ l₁)` (`_zero_of_nonneg`, `_of_nonpos`) | `source` | Ordering $\lambda_1 \ge \lambda_2$ (Proposition 3.2, line 515; follows automatically from $l_2 < 0 < l_1$ in the third case). |
| `(hchar : A.charpoly = (X - C l₁) * (X - C l₂))` (`_zero_of_nonneg`, `_of_nonpos`, `_of_neg_of_pos`) | `source` | Statement that $l_1, l_2$ are the eigenvalues of the $2 \times 2$ matrix $A$ (Proposition 3.2, line 515). |
| `(h₂ : 0 ≤ l₂)` (`collisionIntegral_eq_zero_of_nonneg`) | `source` | Case $\lambda_1 \ge \lambda_2 \ge 0$ (Proposition 3.2, line 520). |
| `(h₁ : l₁ ≤ 0)` (`collisionIntegral_eq_of_nonpos`) | `source` | Case $0 \ge \lambda_1 \ge \lambda_2$ (Proposition 3.2, line 521). |
| `(h₂ : l₂ < 0)`, `(h₁ : 0 < l₁)` (`collisionIntegral_eq_of_neg_of_pos`) | `source` | Case $\lambda_1 > 0 > \lambda_2$ (Proposition 3.2, line 524). |

## 3. Constants and witnesses in the conclusion

All four theorems are exact equalities with explicit closed-form formulas ($0$, $-\pi(\lambda_1 + \lambda_2)$, and $2\sqrt{-\lambda_1 \lambda_2} - (\lambda_1 + \lambda_2)\arccos((\lambda_1 + \lambda_2)/(\lambda_1 - \lambda_2))$) matching Proposition 3.2 verbatim. No unspecified constants or witnesses appear.

## 4. Source against note

- Splitting Proposition 3.2 into four theorems (invariance under equal characteristic polynomial, plus the three exhaustive eigenvalue-sign cases $\lambda_1 \ge \lambda_2 \ge 0$, $0 \ge \lambda_1 \ge \lambda_2$, and $\lambda_1 > 0 > \lambda_2$) covers every assertion of Proposition 3.2.
- Characterizing the eigenvalues of a $2 \times 2$ real symmetric matrix via `A.charpoly = (X - C l₁) * (X - C l₂)` is exact, since a real symmetric $2 \times 2$ matrix has real eigenvalues that are precisely the roots (with multiplicity) of its monic quadratic characteristic polynomial.
- Every formula matches Proposition 3.2 symbol for symbol.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Collision-Integral-Closed-Form.md`, the headline challenge signature `collisionIntegral_closedForm` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:371-378`, and its proof in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` (combining the four theorems from `CollisionIntegral.lean`) agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous in all four cases (e.g., $A = I_2$, $A = -I_2$, $A = \operatorname{diag}(1, -1)$).
- **Junk values:**
  - `collisionIntegral A` integrates a continuous function on $[0, 2\pi]$, so the interval integral is genuine.
  - In `collisionIntegral_eq_of_neg_of_pos`, $l_1 > 0 > l_2$ guarantees $-(l_1 l_2) > 0$ (valid `Real.sqrt` argument), $l_1 - l_2 > 0$ (nonzero denominator), and $|(l_1 + l_2)/(l_1 - l_2)| < 1$ (inside $[-1, 1]$, the genuine domain of `Real.arccos`).
- **Definitions:** `collisionIntegral` and `unitVec` match Proposition 3.2 and `etheta` verbatim.
- **Readability:** Clean and direct.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Collision-Integral-Closed-Form`.
