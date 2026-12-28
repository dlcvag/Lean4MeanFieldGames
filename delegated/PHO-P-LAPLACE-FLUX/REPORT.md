# Report: PHO-P-LAPLACE-FLUX

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Proved (all in `lean/PDEBase/Elliptic/PLaplaceFlux.lean`, no sorry, axioms OK, 58 declarations)

Setting generalized: any real inner product space `E` and any `p > 1` (not only the plane or p < 2).
Finite dimension is needed only for the derivative bound (compactness of annuli).

1. `norm_pFlux`, `continuous_pFlux` (continuity at 0 included; `pFlux_zero` holds for every `p`
   independent of the `0 ^ (p-2)` convention).
2. `hasFDerivAt_pFlux` (`ξ ≠ 0`), `contDiffAt_pFlux`, `contDiffAt_pFluxJac` (any order, `ξ ≠ 0`).
3. `pFluxJac_ellipticity_lower`, `pFluxJac_ellipticity_upper`, `pFluxJac_isSymmetric`,
   `pFluxJac_isSelfAdjoint` (needs `CompleteSpace E`), annulus versions `pFluxJac_annulus_lower`,
   `pFluxJac_annulus_upper` with constants using `min/max` of `a^(p-2)`, `b^(p-2)`.
4. `exists_bound_iteratedFDeriv_pFluxJac` (finite dimension, every order `j`).
5. `pFlux_monotone`, `pFlux_monotone_of_two_le` (`2^(2-p) * ‖ξ-η‖^p`), `pFlux_monotone_of_lt_two`
   (`(p-1) * ‖ξ-η‖^2 * (1+‖ξ‖^2+‖η‖^2)^((p-2)/2)`). Both constants checked correct as stated in the
   brief; the proofs are algebraic (reduction to a function linear or convex in `⟪ξ,η⟫`, checked at
   the endpoints `±‖ξ‖‖η‖`), not via an integral through 0.

## Left out
Nothing from the brief.

## Library overlap
`lean/MFG/Weak/PowerGrowth*.lean` not imported or compared in detail (PDEBase cannot import MFG).
Mathlib has `hasFDerivAt_norm_rpow` only for `‖x‖^p`, not for the flux; not reused.

## New definitions (owner approval needed)
`pFlux`, `pFluxJac`.

## Other files
`docs/proposals/PHO-P-LAPLACE-FLUX.md`; `bibliography/proposed.bib` gets two proposed entries
(Lindqvist 2019, Heinonen-Kilpelainen-Martio); metadata written from memory, to be checked.

## Checks
`lake build PDEBase.Elliptic.PLaplaceFlux check_axioms` OK; `lake exe check_axioms
PDEBase.Elliptic.PLaplaceFlux`: OK (58 declarations). `python3 tools/mfg.py check`: exit 0 (coherence: 1006 notes, 0 problems).
Only warning: the `module` suggestion for `import Mathlib`.

## Unsure
Bibliography metadata (year/edition). Nothing mathematical.
