# Fidelity Audit: `AG-Traceless-Collision-Integral`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Remark 3.3 (`rem:traceless_collision_integral`, lines 579–581), following Proposition 3.2 (lines 510–527).

- **Explicit premises:**
  - $A$ is a real symmetric $2 \times 2$ matrix.
  - $\operatorname{tr} A = 0$.
- **Conclusion:**
  - $I(A) = 2\sqrt{-\det A}$.

## 2. Table of binders and hypotheses

The statement `CrowdCollision.collisionIntegral_of_trace_eq_zero` uses `CrowdCollision.collisionIntegral` and Mathlib's `Matrix.IsSymm`, `Matrix.trace`, `Matrix.det`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{A : Matrix (Fin 2) (Fin 2) ℝ}` | `source` | Real $2 \times 2$ matrix (Proposition 3.2, line 511; Remark 3.3, line 579). |
| `(hA : A.IsSymm)` | `source` | Symmetry of $A$ (Proposition 3.2, line 511). |
| `(htr : A.trace = 0)` | `source` | Traceless condition $\operatorname{tr} A = 0$ (Remark 3.3, line 580). |

## 3. Constants and witnesses in the conclusion

The conclusion is an exact equality with the explicit formula $2\sqrt{-\det A}$, matching Remark 3.3 verbatim. No unspecified constants or witnesses appear.

## 4. Source against note

The note matches Remark 3.3 (`rem:traceless_collision_integral`) word for word.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Traceless-Collision-Integral.md`, the challenge signature in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`, and the proved theorem signature `CrowdCollision.collisionIntegral_of_trace_eq_zero` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/CollisionIntegral.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $A = \operatorname{diag}(1, -1)$ gives $I(A) = 2$).
- **Junk values:** For any real symmetric traceless $2 \times 2$ matrix $A = \begin{pmatrix} a & b \\ b & -a \end{pmatrix}$, $-\det A = a^2 + b^2 \ge 0$, so `√(-A.det)` never hits the negative junk branch of `Real.sqrt`. `collisionIntegral A` integrates a continuous function on $[0, 2\pi]$.
- **Definitions:** `collisionIntegral` matches Proposition 3.2 verbatim.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Traceless-Collision-Integral`.
