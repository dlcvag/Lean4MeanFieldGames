Verdict: PASS

Note: `Trace-Product-Square-Kappa-Bound` (`vault/AnalysisBase/Convex/Trace-Product-Square-Kappa-Bound.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it in this form).
Challenge: `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean` (`AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it in this form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/Trace-Product-Square-Kappa-Bound.md`:
  - $d \in \mathbb{N}$ (implicit dimension of the $d \times d$ matrices), $\kappa \ge 0$;
  - $K, R \in \mathbb{R}^{d \times d}$ with $K - \kappa I$ positive semidefinite and $R$ symmetric.
- Conclusion:
  $$\kappa^2 \operatorname{tr}(R^2) \le \operatorname{tr}\bigl((KR)(KR)\bigr).$$
- **Proof sketch:** Since $(K - \kappa I)$ is positive semidefinite (hence symmetric), $K = (K - \kappa I) + \kappa I$ is real symmetric. Spectral diagonalization gives an orthonormal $U$ such that $K = U \operatorname{diag}(\lambda) U^\top$ with $\lambda_i \ge \kappa \ge 0$. Putting $R' = U^\top R U$ (symmetric), we have
  $$\operatorname{tr}\bigl((KR)^2\bigr) = \operatorname{tr}\bigl((\operatorname{diag}(\lambda) R')^2\bigr) = \sum_{i,j=1}^d \lambda_i \lambda_j (R'_{ij})^2 \ge \kappa^2 \sum_{i,j=1}^d (R'_{ij})^2 = \kappa^2 \operatorname{tr}(R^2).$$

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Matrix dimension $d \in \mathbb{N}$ of the $d \times d$ matrices in `## Statement` |
| `{κ : ℝ}` | ruled (plan.md, section 7, project lemma) | Lower bound scalar $\kappa \in \mathbb{R}$ |
| `(hκ : 0 ≤ κ)` | ruled (plan.md, section 7, project lemma) | Matches $\kappa \ge 0$ (needed so $\lambda_i \ge \kappa \implies \lambda_i \lambda_j \ge \kappa^2$) |
| `{K R : Matrix (Fin d) (Fin d) ℝ}` | ruled (plan.md, section 7, project lemma) | Real $d \times d$ matrices $K, R$ |
| `(hK : (K - κ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)` | ruled (plan.md, section 7, project lemma) | Matches $K - \kappa I$ positive semidefinite (which also enforces symmetry of $K$) |
| `(hR : R.IsSymm)` | ruled (plan.md, section 7, project lemma) | Matches $R$ symmetric |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `κ ^ 2 * (R * R).trace ≤ ((K * R) * (K * R)).trace`, matching `## Statement` identically.
- **Junk values:** Pure matrix multiplication and traces over `Fin d`; no division, `fderiv`, or integrals appear.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $K = \kappa I_d$ gives equality; $K = \operatorname{diag}(2, 3), \kappa = 2, R$ non-diagonal symmetric gives strict inequality).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Trace-Product-Square-Kappa-Bound`.
