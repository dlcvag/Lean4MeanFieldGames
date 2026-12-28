# Report: CONTROL-ACTION-VALUE-BASICS

Status: done. `lean/PDEBase/Control/ActionValueBasics.lean` (406 lines), commit f41f75b6; no `sorry`,
standard axioms only. Results 0 to 3 proved. Adapted from an existing one-dimensional proof.

Changes from TASK.md:
- The standing hypotheses are bundled in two structures, `IsTonelli r L a b B A` and
  `IsReward c M Ac`. `IsTonelli` requires `b > 0`.
- Velocities are in `L^r`, with `r` the growth exponent of `L`.
- `value_growth` assumes only `t ≤ T` (not `0 ≤ t`); `value_terminal` has no hypotheses on the data.

New definitions (need approval): `Euc`, `Admissible`, `path`, `action`, `value`, `youngConst`,
`IsTonelli`, `IsReward`.
