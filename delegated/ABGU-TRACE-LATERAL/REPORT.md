# Report: ABGU-TRACE-LATERAL

Stated and proved in `Existence/TraceLateral.lean` (Proposition 3.21, lateral half, l. 1318-1332):
`traceLat_Wx_ge`, `traceLat_bounds`, `traceLat_limit_bounds`, `traceLat_exists_bound`,
`traceLat_lateral_of_green` (traces given by the library's Gauss-Green identities, as
`exists_rectangle_bv_traces` produces them), `traceLat_intervalIntegrable`, and `traceLat_lateral`
(traces as in `IsBVRect`, the form the final theorem needs).

Used from the library: `RectW1p0.ae_bounds_of_derivSnd_ge_neg`,
`rectangle_bv_traces_ge_of_ae_ge_near_sides`, `rectangle_bv_traces_le_of_ae_le_near_sides`;
from the paper's package: `partialX_phi0_bounds`, `CompactnessLimit`. No new definitions.

Build: `Build completed successfully (9096 jobs).` Preflight: no problems found.

Deviations from the paper: none. The step "take the trace as x -> 0" is the library's order lemma.
Note: `φR ≤ 0` is for ψ = φ - φ⁰; for φ itself the final theorem needs `φR ≤ 1`.
Nothing left undone. Unsure of nothing beyond that `mfg.py check` was not run (instructed not to).
