# Report: CONTROL-OPTIMAL-UNIQUENESS

Status: done, in dimension `d`. `lean/PDEBase/Control/OptimalTrajectoryUniqueness.lean`
(458 lines), commit cc1f7347; no `sorry`, standard axioms only. Statements: `canonical_system`,
`momentum_eq_of_hasGradientAt`, `optimal_unique_of_differentiable`, `ae_unique_optimal`.

Changes from TASK.md:
- `IsSmooth L c` is assumed (`L` of class `C²`; TASK.md asks `C¹`).
- `H` is only convex in `p` (strict convexity is never used); no upper growth of `H` and no growth
  bound on `∂ₚH` are assumed.
- `Lc` (Lipschitz constant of `∂ₓc` in `x`) is an explicit hypothesis.
- The growth of `L` is assumed through `IsTonelli`, not derived from that of `H`.
- The a.e. statement quantifies over admissible optimal velocities and compares paths.

New definition (needs approval): `IsHamiltonian H L q C`.
