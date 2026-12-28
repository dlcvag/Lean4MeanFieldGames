Verdict: PASS

Note: `Trace-Product-Square-Dimension-Bound` (`vault/AnalysisBase/Convex/Trace-Product-Square-Dimension-Bound.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it in this form).
Challenge: `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean` (`AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it in this form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/Trace-Product-Square-Dimension-Bound.md`:
  - $d \in \mathbb{N}$;
  - $K, R \in \mathbb{R}^{d \times d}$ with $K$ positive semidefinite and $R$ symmetric.
- Conclusion:
  $$\bigl(\operatorname{tr}(KR)\bigr)^2 \le d \, \operatorname{tr}\bigl((KR)(KR)\bigr).$$
- **Proof sketch:** If $d = 0$, both sides equal $0$. In general, diagonalize the real symmetric PSD matrix $K = U \operatorname{diag}(\lambda) U^\top$ with orthonormal $U$ and eigenvalues $\lambda_i \ge 0$, and set $R' = U^\top R U$ (symmetric). Then $\operatorname{tr}(KR) = \operatorname{tr}(\operatorname{diag}(\lambda) R') = \sum_{i=1}^d \lambda_i R'_{ii}$ and
  $$\operatorname{tr}\bigl((KR)^2\bigr) = \operatorname{tr}\bigl((\operatorname{diag}(\lambda) R')^2\bigr) = \sum_{i,j=1}^d \lambda_i \lambda_j (R'_{ij})^2 \ge \sum_{i=1}^d \lambda_i^2 (R'_{ii})^2 \ge \frac{1}{d}\Bigl(\sum_{i=1}^d \lambda_i R'_{ii}\Bigr)^2$$
  by dropping nonnegative off-diagonal terms ($\lambda_i, \lambda_j \ge 0$) and applying Cauchy–Schwarz to the $d$ diagonal terms.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Matrix dimension $d \in \mathbb{N}$ in `## Statement` |
| `{K R : Matrix (Fin d) (Fin d) ℝ}` | ruled (plan.md, section 7, project lemma) | Real $d \times d$ matrices $K, R$ |
| `(hK : K.PosSemidef)` | ruled (plan.md, section 7, project lemma) | Matches $K$ positive semidefinite |
| `(hR : R.IsSymm)` | ruled (plan.md, section 7, project lemma) | Matches $R$ symmetric |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `((K * R).trace) ^ 2 ≤ (d : ℝ) * ((K * R) * (K * R)).trace`, matching `## Statement` identically.
- **Junk values:** Pure matrix multiplication and traces over `Fin d` (no division, `fderiv`, or integrals; at `d = 0`, `0 ≤ 0`).
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $K = R = I_d$ gives $d^2 \le d^2$; non-commuting PSD $K$ and symmetric $R$ also satisfy it strictly in general).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Trace-Product-Square-Dimension-Bound`.
