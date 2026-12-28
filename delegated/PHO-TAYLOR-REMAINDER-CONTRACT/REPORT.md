# PHO-TAYLOR-REMAINDER-CONTRACT report

## Written
Notes in `vault/AnalysisBase/Holder/` (all `authored_by: ["claude"]`, source `Die` only): `Taylor-Poly` (definition, no challenge), `Iterated-Deriv-Comp-Add-Smul` (with challenge), `Taylor-Poly-Iterated-FDeriv`, `Taylor-Poly-Remainder-Bound`, `Taylor-Poly-Remainder-Holder`, `Taylor-Poly-Comp-Affine` (last four without challenge). All six names matched results in the module.

Challenge: `Challenges/AnalysisBase/Holder/TaylorJets.lean` and `.json`, with `iteratedDeriv_comp_add_smul` and `iteratedDeriv_comp_add_smul_of_contDiffOn` only, binders written inside each signature. Elaborated with `mfg.py elaborate` (only the two `sorry` warnings).

## Left out of the challenge
Every other target uses `taylorPoly`, which is outside `Spec/` and `Interface/`: the notes Taylor-Poly-Iterated-FDeriv, -Remainder-Bound, -Remainder-Holder, -Comp-Affine and Taylor-Poly have no `challenge` field.

## Headline results with no note name
None. Helper lemmas not given notes: `contDiff_diag_sub`, `iteratedFDeriv_diag_sub_eq_zero`, `sub_taylorPoly_eq_integral` (integral remainder), `integral_one_sub_pow`, `norm_pow_smul_apply_le`, `taylorPoly_add`.

## Issues
- Cartan's key `cartanDifferentialCalculus1971` is only in `bibliography/proposed.bib`, so it is not in `sources`; only `Die` (Dieudonné) is. I did not check the Section 8.14 page numbers, and the notes say so; no theorem number is cited.
- Nothing vacuous or false found. `taylorPoly` uses junk derivatives for non-smooth u (stated in the notes); the Hölder bound is more general than the source (any beta > 0, any real C).
- Preflight passes with two warnings: the Lean signatures of the two challenge targets use file-level `variable` binders, so they are "not written as in the challenge". The challenge cannot use variable lines, and `lean/` was not to be changed.
- `fix` made no change. Note ids/lean names in front matter were not machine-checked beyond preflight; no library build was run.

## Addendum, 22 December 2026

After this report, on the branch `statements/pho-taylor-remainder`, `taylorPoly` moved unchanged to
`lean/AnalysisBase/Spec/Holder/Taylor.lean`. The challenge now states every result that the notes
name, 15 targets, and the five theorem notes all name it. Four notes were also corrected.
