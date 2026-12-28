# Report: CONTROL-TONELLI-EXISTENCE

Status: done. `lean/PDEBase/Control/TonelliExistence.lean` (509 lines), commit d4d47bd5; no `sorry`,
standard axioms only. Main theorem `exists_minimizer` (needs `t ≤ T` only).

Changes from TASK.md:
- Result 1 (bounded minimizing sequences) is not a standalone theorem: it is `action_ge_half` plus
  a bound inside the existence proof.
- Weak compactness in `Lp (Euc d)` is proved coordinatewise from the scalar library theorem
  (`exists_subseq_weakly_tendsto_euclidean`).
- Lower semicontinuity uses `AnalysisBase.Convex.integral_le_liminf_of_weakly_tendsto_curve`.

New definitions (need approval): `coordProj`, `coordEmb`.
