# Report: CONTROL-DYNAMIC-PROGRAMMING

Status: done. `lean/PDEBase/Control/DynamicProgramming.lean` (429 lines), commit ad024580; no
`sorry`, standard axioms only. Results 1 to 6 proved, including `value_dpp` as an equality.

Changes from TASK.md:
- Results 4 and 5 (Lipschitz in space, semiconcavity) use ε-optimal velocities, so they do not
  need existence of minimizers.
- Result 6 (`value_time_lipschitz`): the constant in TASK.md used the upper bound of `L` where the
  lower bound `L ≥ -b` is needed. The proved constant is
  `max (B+M) ((K + T*(A+Ac)) * Mv + b + M)`. Extra hypotheses: `0 ≤ Ac`, `0 ≤ Mv`, `0 ≤ t`, and the
  speed bound `hspeed` for optimal velocities (discharged in CONTROL-FIRST-VARIATION).

New definition (needs approval): `concat`.
