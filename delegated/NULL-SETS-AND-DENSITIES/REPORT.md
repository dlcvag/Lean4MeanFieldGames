# Report: NULL-SETS-AND-DENSITIES

Status: done, in dimension `d` (no fallback). `lean/AnalysisBase/Transport/NullSetsAndDensities.lean`
(237 lines), commit ac7a2d9e; no `sorry`, standard axioms only.

- `map_absolutelyContinuous_of_lipschitzOn_inverse`: as in TASK.md; proved through Hausdorff
  measure and the uniqueness of Haar measure.
- `exists_jointDensity`: as in TASK.md.
- `ae_ae_notMem_of_null`: changed. `E` is a general measurable space and the hypothesis is almost
  everywhere on `[0,T]`. Two corollaries added for marginals with a jointly measurable density:
  `ae_marginal_null`, `ae_ae_notMem_of_marginal`.

No new definitions.
