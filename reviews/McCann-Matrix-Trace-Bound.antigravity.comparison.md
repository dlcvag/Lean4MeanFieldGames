Verdict: PASS

Note: `McCann-Matrix-Trace-Bound` (`vault/AnalysisBase/Convex/McCann-Matrix-Trace-Bound.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states this matrix form).
Challenge: `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean` (`AnalysisBase.Convex.mccann_matrix_trace_nonneg`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states this matrix form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/McCann-Matrix-Trace-Bound.md`:
  - $d \ge 1$;
  - $K, R \in \mathbb{R}^{d \times d}$ with $K$ positive semidefinite and $R$ symmetric;
  - $m, P, P' \in \mathbb{R}$ with $P \ge 0$ and $(1 - 1/d) P \le m P'$.
- Conclusion:
  $$P \operatorname{tr}\bigl((KR)^2\bigr) + (mP' - P)\bigl(\operatorname{tr}(KR)\bigr)^2 \ge 0.$$
- **Proof sketch:** Since $d \ge 1$, $1/d$ is positive without division by zero. By `Trace-Product-Square-Dimension-Bound` (`trace_mul_sq_ge_sq_trace_div_d`), $(\operatorname{tr}(KR))^2 \le d \, \operatorname{tr}((KR)^2)$, so $\operatorname{tr}((KR)^2) \ge (\operatorname{tr}(KR))^2 / d$. Since $P \ge 0$, multiplying by $P$ and adding $(mP' - P)(\operatorname{tr}(KR))^2$ gives
  $$P \operatorname{tr}((KR)^2) + (mP' - P)(\operatorname{tr}(KR))^2 \ge \left(mP' - \left(1 - \frac{1}{d}\right)P\right)(\operatorname{tr}(KR))^2 \ge 0.$$

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Matrix dimension $d \in \mathbb{N}$ in `## Statement` |
| `(hd : 1 ≤ d)` | ruled (plan.md, section 7, project lemma) | Matches $d \ge 1$ in `## Statement`, preventing `1 / d = 0` junk |
| `{K R : Matrix (Fin d) (Fin d) ℝ}` | ruled (plan.md, section 7, project lemma) | Real $d \times d$ matrices $K, R$ |
| `(hK : K.PosSemidef)` | ruled (plan.md, section 7, project lemma) | Matches $K$ positive semidefinite |
| `(hR : R.IsSymm)` | ruled (plan.md, section 7, project lemma) | Matches $R$ symmetric |
| `{m P P' : ℝ}` | ruled (plan.md, section 7, project lemma) | Real scalars $m, P, P'$ |
| `(hP0 : 0 ≤ P)` | ruled (plan.md, section 7, project lemma) | Matches $P \ge 0$ |
| `(hMcCann : (1 - 1 / (d : ℝ)) * P ≤ m * P')` | ruled (plan.md, section 7, project lemma) | Matches McCann's pointwise condition $(1 - 1/d)P \le mP'$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `0 ≤ P * ((K * R) * (K * R)).trace + (m * P' - P) * ((K * R).trace) ^ 2`, matching `## Statement` identically.
- **Junk values:** `hd : 1 ≤ d` guarantees `(d : ℝ) ≥ 1 > 0`, so `1 / (d : ℝ)` is never division by zero. All matrix products and traces are finite sums.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $d = 2$, $K = R = I_2$, $P = 1$, $m = P' = 1$ gives $2 + 0 \ge 0$; or $K = I_2, R = \mathrm{diag}(1, -1), P = 2, m P' = 1$ gives $4 + 0 \ge 0$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `McCann-Matrix-Trace-Bound`.
