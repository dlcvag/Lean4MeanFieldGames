# Report: ABGU-LINKING-CONVERSE

## Proved (all in `LinkingConverse.lean`, namespace `RankingMFPChallenge`, no `sorry`)
The target `Theorems.linking_mfp_to_potential`, with exactly the challenge's signature, and its lemmas
`converse_contDiffOn_partialX`, `converse_contDiffOn_partialT`, `converse_contDiffOn_flux`,
`converse_flux_compat`, `converse_exists_potential`, `converse_Fj_eq`, `converse_Fm_eq`,
`converse_FjAlong_eq`, `converse_FmAlong_eq`, `converse_hamilton_jacobi_closed`,
`converse_hasDerivAt_integral`, `converse_potential_equation`, `converse_u_eq_reconstruct`,
`converse_potential_boundary`. Statements are listed in `PROPOSAL.md`. Nothing is left unproved.

## Reused
`rect_poincare_lemma`, `rect_contDiffOn_partials`, `rect_mixed_partials_symm`, `rect_hasDerivAt_interior`,
`rect_ftc_slice_snd/fst`, `rect_continuousOn_partials`, `rect_c1_integral_snd`
(`AnalysisBase.Domains`); `DvL_neg_DpH`, `H_neg_DvL` (`Lagrangian.lean`); `mem_boundaryRect_iff`,
`phi0_at_*` (`ReferencePotential.lean`). No new definitions.

## Deviations / places the paper needs more than it says
* The paper differentiates the HJ equation in `x` through `H` (persp_HJ). Here `(F_m)_x` is obtained from
  `F_m(y,-φ_t,φ_x) = -H(y,u_x) = -u_t - ∫₀ʸ m` (HJ itself), so the derivative is `-u_{tx} - m`, and
  `u_{tx} = u_{xt}` closes the equation. Same computation, no chain rule through `H`, so no regularity of
  `H` in `x` is used (only the Legendre identities). Mathematically equivalent; recorded in the module docstring.
* The Hamilton-Jacobi equation is asked in `Ω` only by `IsClassicalMFP`; the paper uses it at `x = 0`. It is
  extended to `Ω̄` by continuity (`converse_hamilton_jacobi_closed`).
* The zero flux is given for `t ∈ (0,T)`; it is extended to `[0,T]` by continuity (paper says "for all t ∈ [0,T]").
* The paper's "unique φ" is not needed; existence only, via the explicit potential.
* No finding on `Spec/`: the definitions did not block the proof. `hdata` is used only for `initial_mass`
  and the `phi0` facts; `hH` for the Legendre identities and `DpH` regularity.

## Build
`cd examples/AlmadehBakaryanGomesUcer2026 && python3 <main>/tools/mfg.py with-slot --purpose ABGU-LINKING-CONVERSE -- lake build Papers.AlmadehBakaryanGomesUcer2026.LinkingConverse`
-> `Build completed successfully (9058 jobs).` Only linter warnings remain (`show` style, 4 places).
`python3 tools/mfg.py preflight`: no problems. I did not run the full `mfg.py check` (needs the whole slot).
