# Report: PHO-HOLDER-JET-PRODUCT

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Summary of Implementation

Implemented quantitative `C^{m,κ}` jet bounds, descent estimates, derivative/isometry/gradient shifts, and bilinear product bounds in `lean/AnalysisBase/Holder/JetBounds.lean` (namespace `AnalysisBase.Holder`), with signatures documented in `docs/proposals/PHO-HOLDER-JET-PRODUCT.md`.

1. **Basic helpers and algebra (`HolderOnWith` and `HolderJetBound`):**
   - `holderOnWith_of_norm_sub_le`, `norm_sub_le_of_holderOnWith`, `holderOnWith_add`, `holderOnWith_neg`, `holderOnWith_sub`, `holderOnWith_smul_real`.
   - `HolderJetBound` structure plus `of_norm_le`, `norm_iteratedFDeriv_sub_le`, `mono_const`, `mono_set`, `zero`, `const`, `add`, `fun_add`, `neg`, `sub`, `smul`, and `fun_smul`.
2. **Descent from `C^{m+1}` to `C^{m,κ}` (`κ ≤ 1` on convex open sets of diameter at most `d`):**
   - `holderOnWith_iteratedFDeriv_of_norm_succ_le`: `‖D^{m+1} f‖ ≤ L` gives `HolderOnWith (L * Real.toNNReal (d ^ (1 - (κ : ℝ)))) κ (iteratedFDeriv ℝ m f) U`.
   - `HolderJetBound.of_contDiffOn_succ`, `HolderJetBound.holderOnWith_of_le`, and `HolderJetBound.of_succ` with explicit constant `L * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))`.
3. **Derivative, linear isometry, and gradient shifts:**
   - `norm_iteratedFDeriv_fderiv_sub`, `norm_iteratedFDeriv_comp_left_sub`, `norm_iteratedFDeriv_comp_left_sub_of_equiv`, `norm_iteratedFDeriv_comp_right_sub_of_equiv`, `HolderJetBound.comp_linearIsometry`, and `HolderJetBound.fderiv`.
   - Hilbert-space gradient shifts (`[InnerProductSpace ℝ H] [CompleteSpace H]`, no finite-dimensionality): `contDiffOn_gradient_of_isOpen`, `norm_iteratedFDeriv_gradient`, `norm_iteratedFDeriv_gradient_sub`, and `HolderJetBound.gradient`.
4. **Bilinear Leibniz bounds and bilinear products:**
   - `norm_iteratedFDeriv_le_of_bilinear_of_isOpen`, `norm_iteratedFDeriv_sub_le_of_bilinear` (across arbitrary universes via `ULift` isometric equivalences), `HolderJetBound.bilinear_zero` (`2 * ‖B‖₊ * K₁ * K₂` on arbitrary sets), and `HolderJetBound.bilinear` (`2 ^ (m + 1) * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ)))) * ‖B‖₊ * K₁ * K₂` on convex open sets of diameter at most `d`).

## Changed Files

- `lean/AnalysisBase/Holder/JetBounds.lean` (created; 900 lines, max line length ≤ 100 columns)
- `docs/proposals/PHO-HOLDER-JET-PRODUCT.md` (created; proposal and verbatim signatures for all 37 public declarations)
- `delegated/PHO-HOLDER-JET-PRODUCT/REPORT.md` (this report)

`bibliography/proposed.bib` did not need edits because both `GilTru` and `giaquinta2013introduction` already exist in `bibliography/mfgv10_nn.bib`.

## New Definitions and Design Notes

- **New definition needing approval:** `AnalysisBase.Holder.HolderJetBound` (a `Prop`-valued structure bundling `ContDiffOn ℝ m f U`, uniform derivative bounds up to order `m`, and `HolderOnWith K κ (iteratedFDeriv ℝ m f) U`, built directly over Mathlib's `ContDiffOn` and `HolderOnWith` as directed by `docs/HOLDER_PLAN.md`).
- **Use of `iteratedFDeriv`:** Statements use `iteratedFDeriv` rather than `iteratedFDerivWithin`; on open sets `U` the two agree everywhere on `U` (`iteratedFDerivWithin_of_isOpen`), avoiding repeated `UniqueDiffOn` arguments in shift identities while keeping zero-order and linear rules valid on arbitrary sets.
- **Counterexample to the illustrative constant `2 ^ m * (1 + d ^ κ)` in `TASK.md`:** At `m = 0` and small diameter `d` with `d ^ κ < 1 / 2` (for instance `U = (0, d) ⊆ ℝ` with `f(x) = g(x) = 1 - d ^ κ + x ^ κ` and `0 < κ ≤ 1`), `K₁ = K₂ = 1`, yet `(f g)(d) - (f g)(0) = (2 - d ^ κ) * d ^ κ > (1 + d ^ κ) * d ^ κ`. Using `2 ^ (m + 1) * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))` (and `2 * ‖B‖₊ * K₁ * K₂` in `bilinear_zero`) is valid uniformly for all `m : ℕ`, `κ ≤ 1`, and `d`.

## Checks

All builds and axiom checks were run through `python3 tools/mfg.py with-slot --light`:

- `python3 tools/mfg.py with-slot --light --purpose "build JetBounds and check_axioms" -- lake build AnalysisBase.Holder.JetBounds check_axioms`: exited 0 (`Build completed successfully (9053 jobs).`); only the standard `import Mathlib` module-system warning was emitted.
- `python3 tools/mfg.py with-slot --light --purpose "check axioms for JetBounds" -- lake exe check_axioms AnalysisBase.Holder.JetBounds`: exited 0 (`check_axioms: OK (51 declarations)`).
- Line length and hygiene: `900` lines, `0` lines over 100 columns; static hygiene scan clean (zero `sorry`, axioms, metaprogramming, `maxHeartbeats`, file-level `universe`, `TauCeti`, or `vendor` references).
- `docs/proposals/PHO-HOLDER-JET-PRODUCT.md`: Python check verified all 37 fenced blocks match `lean/AnalysisBase/Holder/JetBounds.lean` verbatim in declaration order.
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`

## Unsure

- Full `python3 tools/mfg.py check` was not run in this clone per `AGENTS.md` ("Don't run a full `mfg.py check` on a branch before landing it on this machine").
- `literature/` is not present in delegated clones, so references to `GilTru` and `giaquinta2013introduction` follow standard textbook citations and keys verified in `bibliography/mfgv10_nn.bib` rather than direct inspection of PDFs here.
