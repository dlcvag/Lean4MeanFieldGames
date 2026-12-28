# Report: CONTROL-TRAJECTORY-SEPARATION-1D

Status: done (dimension one, by design). `lean/PDEBase/Control/TrajectorySeparation.lean`
(314 lines), commit 081c9bea; no `sorry`, standard axioms only. `trajectory_separation`:
`exp(-Cstar·t)·‖y - z‖ ≤ ‖γy t - γz t‖`. The new lemma `optimal_pair` holds in dimension `d`.

Changes from TASK.md:
- Stated in `Euc 1` with norms, not in `ℝ`.
- `Cstar = Lip·Cu + Lip`, with `Lip` a Lipschitz constant of `∂ₚH` on a box; not the explicit
  constant of TASK.md.
- Semiconcavity comes from `value_semiconcave`, so the second-difference hypotheses and
  `BL, Bc, Cg ≥ 0` are assumed; `Cu = T(BL+Bc)+Cg`.
- The hypothesis `hR₀` is unused.
