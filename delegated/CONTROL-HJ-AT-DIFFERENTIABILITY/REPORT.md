# Report: CONTROL-HJ-AT-DIFFERENTIABILITY

Status: done, in dimension `d`. `lean/PDEBase/HamiltonJacobi/ValueFunctionEquation.lean`
(502 lines), commit 2bab548a; no `sorry`, standard axioms only. Statements: `hj_ge`, `hj_le`,
`hj_at_differentiability`, `hj_ae` (stated with `∃ ℓ, HasFDerivAt …`, so not vacuous).

Changes from TASK.md:
- Extra hypotheses `hAc` and `IsSmooth L c`, needed for the speed bound.
- The `≤` half does not use the Jensen and subsequence route proposed in TASK.md. Fenchel's
  inequality is integrated along an optimal path, with `H` Lipschitz in `x` and the speed bound.
- The `≥` half uses near-maximizers of the supremum.
- For the a.e. statement, time is clamped to `[0,T]` (`valueExt`) to get a globally Lipschitz
  function.

New definitions (need approval): `hamiltonian`, `gradX`.
