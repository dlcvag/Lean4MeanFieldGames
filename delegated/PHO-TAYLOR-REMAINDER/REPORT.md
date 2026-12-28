# PHO-TAYLOR-REMAINDER report

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Stated and proved (`lean/AnalysisBase/Holder/TaylorJets.lean`, namespace `AnalysisBase.Holder`)

No `sorry`. `check_axioms` is OK (42 declarations). `E`, `F` are real normed spaces; no finite
dimension is needed anywhere. Results with integrals assume `[CompleteSpace F]`.

1. Ray derivatives: `iteratedDeriv_comp_add_smul` (pointwise `ContDiffAt`, more general than
   open `U`), and `iteratedDeriv_comp_add_smul_of_contDiffOn` for open `U`.
2. Taylor polynomial: `contDiff_taylorPoly`, `iteratedFDeriv_taylorPoly_succ` (and
   `_eq_zero` for every order above `k`), `taylorPoly_self`, `iteratedFDeriv_taylorPoly_diag`
   (diagonal jets up to `k`), `iteratedFDeriv_taylorPoly_const` and
   `iteratedFDeriv_taylorPoly_const_diag` (the `k`-th derivative is constant with diagonal values
   `Dᵏu(x₀)[w]ᵏ`). Helpers: `contDiff_diag_sub`, `iteratedFDeriv_diag_sub_eq_zero`,
   `taylorPoly_add_smul`.
3. `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`: `‖u x - taylorPoly k u x₀ x‖ ≤
   M/(k+1)! * ‖x-x₀‖^(k+1)`.
4. `norm_sub_taylorPoly_le_of_holder` (`C/k! * ‖x-x₀‖^(k+β)`) and the corollary
   `norm_le_of_holder_of_iteratedFDeriv_eq_zero`. Generalized: `β ≤ 1` and `0 ≤ C` are not needed
   (`0 < β` is kept so the exponent is meaningful; `0 ≤ C` follows when `x ≠ x₀`). Helpers
   `sub_taylorPoly_eq_integral`, `integral_one_sub_pow`, `norm_pow_smul_apply_le`, `taylorPoly_add`.
5. `taylorPoly_comp_affine` (any `b + L z` with `L` a continuous linear equivalence between
   different spaces) and `taylorPoly_comp_smul` (`ρ ≠ 0`).

## Left out

- Equality of the full multilinear maps `Dʲ(taylorPoly k u x₀)(x₀) = Dʲu(x₀)` for `C^k` `u`. It
  needs symmetry of `Dʲu(x₀)` for `j ≥ 3`, and Mathlib has symmetry only for `j = 2`
  (`ContDiffAt.isSymmSndFDerivAt`). I did not start the induction on transpositions; only the
  diagonal statement is proved.

## What Mathlib already had

`map_add_eq_sum_add_integral_iteratedFDeriv` (Mathlib/Analysis/Calculus/TaylorIntegral.lean) is the
multivariable Taylor formula with integral remainder along a segment; results 3 and 4 estimate that
integral directly, so Mathlib's one-variable `taylor_mean_remainder_bound` was not used. Mathlib has
no multivariable Taylor polynomial. TauCeti was not searched in depth for this (nothing needed).

## New definitions (need the owner's approval)

`AnalysisBase.Holder.taylorPoly`.

## Other files

`docs/proposals/PHO-TAYLOR-REMAINDER.md`; `bibliography/proposed.bib` gains Cartan's
*Differential Calculus* (Dieudonné already is key `Die`). No lean/AnalysisBase.lean umbrella edit
was allowed, so the module is not yet imported by it.

## Unsure

`CompleteSpace F` is assumed where an integral occurs; it could be dropped by passing to the
completion. The `Mathlib` import produces the usual "module system" linter warning, as elsewhere.
