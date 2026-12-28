# Report: `EVANS-VECTOR-FIELD-ZEROS`

## Summary

Formalized the Lemma ("Zeros of a vector field") of Section 9.1 (printed p. 529; PDF p. 541) of Lawrence C. Evans, *Partial Differential Equations*, 2nd edition, in `lean/AnalysisBase/FixedPoints/VectorFieldZeros.lean`, with the proposal in `docs/proposals/EVANS-VECTOR-FIELD-ZEROS.md`:

- `AnalysisBase.FixedPoints.exists_zero_closedBall_of_inner_nonneg`: general finite-dimensional real inner product space version (assuming only `ContinuousOn v (Metric.closedBall 0 r)`).
- `AnalysisBase.FixedPoints.exists_zero_closedBall_euclidean_of_inner_nonneg`: specialization to `EuclideanSpace ℝ (Fin n)` with `Continuous v`.

Nothing was left unproved.

## Reuse & Proof

- Searched `lean/`, `examples/`, and Mathlib: the lemma was not previously formalized, and `AnalysisBase.FixedPoints.schauder_fixed_point` (in `lean/AnalysisBase/FixedPoints/Schauder.lean`) already provides Brouwer's fixed point theorem on any nonempty compact convex subset of a real normed space.
- Followed Evans's proof directly: assuming `v` has no zero in `Metric.closedBall 0 r`, applied `schauder_fixed_point` to `w x = -(r / ‖v x‖) • v x` on `Metric.closedBall 0 r` to obtain a fixed point `z` with `‖z‖ = r`, yielding the contradiction `r ^ 2 = -(r / ‖v z‖) * ⟪v z, z⟫_ℝ ≤ 0`.
- Note on notation: Evans writes `B(0, r)` for the closed ball `{x | ‖x‖ ≤ r}` (`Metric.closedBall 0 r`).

## New Definitions

None.

## Verification

- `lake build AnalysisBase.FixedPoints.VectorFieldZeros check_axioms`: succeeded (`Build completed successfully (9054 jobs)`), zero errors and zero style warnings.
- `lake exe check_axioms AnalysisBase.FixedPoints.VectorFieldZeros`: `check_axioms: OK (111 declarations)`.
- `python3 tools/mfg.py check`: exited with code `0` (`check_replay: OK (11208 declarations in 470 modules), in 90 s`, `check_axioms: OK (10369 declarations)`, `coherence: 462 notes, 0 problems`).
- Only allowed files created/modified:
  - `lean/AnalysisBase/FixedPoints/VectorFieldZeros.lean`
  - `docs/proposals/EVANS-VECTOR-FIELD-ZEROS.md`
  - `delegated/EVANS-VECTOR-FIELD-ZEROS/REPORT.md`
