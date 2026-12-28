# Report: `PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS`

## Prerequisites and Branch Check

- Branch: `work/PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS` (verified via `git branch --show-current`).
- Prerequisites verified on `main`:
  - `lean/PDEBase/Parabolic/SchauderConstantCoefficients.lean`
  - `lean/PDEBase/Parabolic/WholeSpaceOneSidedBound.lean`

## Summary of What Was Stated and Proved

All eight requested results (core Results 1–5, corollary 6, and optional Results 7–8) were formalized
and proved without `sorry`, custom axioms, or metaprogramming, across five Lean modules plus the
proof-first proposal document:

1. **`lean/AnalysisBase/Holder/ParabolicInterpolation.lean` (651 lines, `AnalysisBase.Holder`) — Results 1(a)–(e) & Hessian symmetry:**
   - **1(a):** `norm_holderSpace_compBilinear_refined_le`, `norm_holderSpace_smul_refined_le`,
     `ParabolicHolderSpace.norm_mulLeftL_refined_le` (separating `‖a‖_∞ * ‖h‖` from
     `[a]_α * ‖h‖_∞`).
   - **1(b):** `ParabolicC2HolderSpace.spaceDeriv_interpolation_uniform` (interval-uniform Ehrling
     interpolation for `spaceDerivHolderL hα.le u`, with `C` quantified before `t₀, t₁, u`).
   - **1(c):** `ParabolicC2HolderSpace.value_interpolation_uniform` (interval-uniform Ehrling
     interpolation for `valueHolderL hα u`).
   - **1(d):** `ParabolicC2HolderSpace.spaceSecondDeriv_sup_interpolation_uniform` (interval-uniform
     Ehrling interpolation for `‖holderSpace_toBCF u.hess‖` for `0 < α`, using mixed second
     differences without requiring Hessian symmetry).
   - **1(e):** `exists_parabolicHolderSpace_of_lipschitz` (existence theorem embedding bounded
     space/time-Lipschitz functions into `ParabolicHolderSpace α` with norm `≤ 5 * M`).
   - **Symmetry helper for Result 8:** `ParabolicC2HolderSpace.hess_symm`.
2. **`lean/AnalysisBase/Holder/ParabolicSmoothMul.lean` (711 lines, `AnalysisBase.Holder`) — Result 2:**
   - New public definition `ParabolicC2HolderSpace.mulSeparable` for multiplying
     `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`α ≤ 1`) by a separable cutoff `(x, t) ↦ φ x * ψ t`
     (`ContDiff ℝ 3 φ`, `ContDiff ℝ 2 ψ`, derivative bounds `≤ M`).
   - `@[simp]` lemmas `mulSeparable_val`, `mulSeparable_grad`, `mulSeparable_hess`,
     `mulSeparable_dt`, `mulSeparable_traceAt_apply`.
   - `mulSeparable_traceAt_eq_zero` (preservation of zero initial/fixed-time trace via
     `CkHolderSpace.ext`).
   - `ParabolicC2HolderSpace.norm_mulSeparable_le` (`‖ζu‖ ≤ 552 * M ^ 2 * ‖u‖`, independent of
     `t₀, t₁, α, u`).
   - `exists_contDiff_cutoff_bounds` (center-independent rescaled `ContDiffBump` cutoffs with
     `‖iteratedFDeriv ℝ j φ x‖ ≤ M * (r⁻¹) ^ j`).
3. **`lean/PDEBase/Parabolic/ParabolicC2HolderMaximum.lean` (238 lines, `PDEBase.Parabolic`) — Result 3 & symmetrization:**
   - `parabolicOp_symmetrize`: shows replacing `a i j` by `(1 / 2) • (a i j + a j i)` leaves
     `ParabolicC2HolderSpace.parabolicOp` unchanged by `ParabolicC2HolderSpace.hess_symm`.
   - `parabolicC2Holder_sup_bound`: sup bound
     `‖u.val‖ ≤ Real.exp (K * (t₁ - t₀)) * (‖traceAt t₀ u‖ + (t₁ - t₀) * ‖parabolicOp hα a b c u‖)`
     for `α ≤ 1`, `t₀ ≤ t₁`, positive semidefinite `a` (without symmetry), via time clamping and
     `whole_space_parabolic_two_sided_bound`.
4. **`lean/PDEBase/Parabolic/SchauderLocalization.lean` (996 lines, `PDEBase.Parabolic`) — Split localization machinery:**
   - Allowed by `packet.toml` so both `SchauderLocalization.lean` (996 lines) and
     `SchauderVariableCoefficients.lean` (535 lines) remain under 1,000 lines.
   - `parabolicOp_mulSeparable_le`: commutator estimate for `parabolicOp` composed with
     `ParabolicC2HolderSpace.mulSeparable`.
   - `parabolic_schauder_local_zero_trace`: coefficient freezing via outer cutoff modification
     `a_tilde = A₀ + η (a - A₀)` and reduction to `parabolic_schauder_small_oscillation`.
   - `parabolic_schauder_patching_zero_trace`: patching local estimates over `dist p q ≤ r`,
     bounding `‖v.dt‖_∞` pointwise from the PDE, absorbing lower-order terms via Results 1(b)–(d),
     and eliminating `‖v.val‖` via Result 3.
5. **`lean/PDEBase/Parabolic/SchauderVariableCoefficients.lean` (535 lines, `PDEBase.Parabolic`) — Results 4, 5, 6, 7, 8:**
   - **Result 4:** `parabolic_schauder_small_oscillation` (`∃ δ > 0, ∀ K, ∃ C ≥ 0`, quantifier order
     preserved so `δ` depends only on `n, α, lam, Lam, T_max`, no symmetry/ellipticity assumed on
     `a`).
   - **Results 5 & 8:** `parabolic_schauder_global` (`∃ C ≥ 0` quantified before
     `t₀, t₁, a, b, c, u`), subtracting `heat_parabolicC2Holder_exists_estimate` with `f = 0` to
     reduce to zero trace, symmetrizing `a` via `parabolicOp_symmetrize`, and dropping both `Λ`
     and symmetry of `a`.
   - **Result 6:** `parabolic_schauder_unique` (Cauchy uniqueness on `t₀ < t₁` without `Λ` or
     symmetry of `a`).
   - **Result 7:** `parabolic_schauder_lsu_estimate` (augments `parabolic_schauder_global` with
     `⨆ x, nnHolderNorm ((1 + α) / 2) (fun t => u.grad ⟨x, t⟩)` using
     `ParabolicC2HolderSpace.norm_spaceDeriv_time_sub_le`).
6. **`docs/proposals/PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS.md` (905 lines):**
   All 26 public declarations with design choices, source citations, and exact verbatim Lean
   signatures verified byte-for-byte against the `.lean` files.

## Generalizations and Retained Hypotheses

- **Upper ellipticity `Λ` dropped (Results 5–8):** Since `|a i j p| ≤ ‖a i j‖ ≤ K`,
  Cauchy–Schwarz (`quadratic_upper_bound_entry`) supplies `Lam = n * max K 0` automatically,
  weakening the theorem hypotheses relative to the setting description. `Lam` is kept in
  `parabolic_schauder_small_oscillation` where `A₀` is independent of `K`.
- **Symmetry of `a` dropped (Results 3, 5, 6, 7 via Result 8):** Because `u.hess p` is symmetric
  (`ParabolicC2HolderSpace.hess_symm`), `parabolicOp` depends only on the symmetric part
  `(1 / 2) • (a i j + a j i)` (`parabolicOp_symmetrize`), which preserves both `lam`-ellipticity
  and `‖·‖ ≤ K`. Only `A₀` in `parabolic_schauder_small_oscillation` retains symmetry (for
  spectral diagonalization in `constParabolic_schauder_apriori`).
- **General normed spaces in `AnalysisBase/Holder`:** All interpolation results (1(a)–(e)),
  `hess_symm`, `mulSeparable`, and `exists_contDiff_cutoff_bounds` are proved for general real
  normed spaces `E, F` (and general `MetricSpace X` for 1(a)), rather than `EuclideanSpace ℝ (Fin n)`.
- **`t₀ ≤ t₁` vs `t₀ < t₁`:** `parabolicC2Holder_sup_bound` holds on `t₀ ≤ t₁`, while Schauder
  estimates and uniqueness retain `t₀ < t₁` because `u.dt` on a single-instant slab `t₀ = t₁` is
  not determined by `u.val` (`ParabolicC2HolderSpace.ext_of_val_eq` requires `t₀ < t₁`).
- **Exponent hypotheses:** `1(a)` and `hess_symm` require no `α` bound; `1(c)`, `1(e)`, Result 2,
  Result 3, and commutator/local lemmas require only `α ≤ 1`; `1(b)` keeps `α < 1`; `1(d)`
  genuinely requires `0 < α` (fails at `α = 0` via `sin (k x) / k^2`); Results 4–8 keep
  `0 < α < 1` (needed by 1(d) and `constParabolic_schauder_apriori`).

## Existing Material in Mathlib, TauCeti, and the Library

- **Library (`AnalysisBase.Holder`):** `HolderSpace`, `holderSpace_norm_def`, `holderSpace_toBCF`,
  `holderSpace_compBilinear`, `holderSpace_const`, `ParabolicSlab`, `ParabolicHolderSpace`,
  `ParabolicHolderSpace.mulLeftL`, `ParabolicHolderSpace.ofSpatialTemporalHolder`,
  `ParabolicC2HolderSpace`, `ParabolicC2HolderSpace.parabolicOp`, `traceAt`, `valueHolderL`,
  `spaceDerivHolderL`, `dirDerivHolderL`, `dirSecondDerivHolderL`,
  `ParabolicC2HolderSpace.norm_spaceDeriv_time_sub_le`, `CkHolderSpace.ext`.
  (Private helpers in `ParabolicSpace.lean` such as `holderWith_of_cutoff` could not be imported, so
  a clean private `holderWith_of_cutoff` was written locally.)
- **Library (`PDEBase.Parabolic`):** `constParabolicOp`, `constParabolicOp_apply`,
  `heat_parabolicC2Holder_exists_estimate`, and `constParabolic_schauder_apriori` from
  `SchauderConstantCoefficients.lean`; `whole_space_parabolic_two_sided_bound` from
  `WholeSpaceOneSidedBound.lean`.
- **Mathlib:** `ContDiffBump`, `HasCompactSupport.iteratedFDeriv`,
  `Continuous.bounded_above_of_compact_support`, `ContDiffAt.isSymmSndFDerivAt`,
  `Convex.norm_image_sub_le_of_norm_fderiv_le`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`,
  `continuousMultilinearCurryFin1`, `continuousMultilinearCurryRightEquiv'`, and `HolderWith`.
- **Bibliography:** `krylovLecturesEllipticParabolicHolder1996` was already present in
  `bibliography/proposed.bib`, and `Lad`, `GilTru`, `evansPartialDifferentialEquations2010` are in
  `bibliography/mfgv10_nn.bib`, so `bibliography/proposed.bib` needed no modification.

## New Public Definitions Needing Owner Approval

1. `AnalysisBase.Holder.ParabolicC2HolderSpace.mulSeparable` in
   `lean/AnalysisBase/Holder/ParabolicSmoothMul.lean` (pointwise product of
   `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` by a separable smooth cutoff `(x, t) ↦ φ x * ψ t`).
   Result 1(e) (`exists_parabolicHolderSpace_of_lipschitz`) was stated as an existence theorem, and
   all auxiliary cutoff and algebraic helpers were kept `private`.

## Verification

- **Build (via `with-slot`):**
  `python3 tools/mfg.py with-slot --purpose "Build variable-coefficient Schauder modules and check_axioms" -- lake build AnalysisBase.Holder.ParabolicInterpolation AnalysisBase.Holder.ParabolicSmoothMul PDEBase.Parabolic.ParabolicC2HolderMaximum PDEBase.Parabolic.SchauderLocalization PDEBase.Parabolic.SchauderVariableCoefficients check_axioms`
  Exited `0`: `Build completed successfully (9088 jobs).` Zero linter/unused-`simp` warnings and zero errors across all 5 files.
- **Axiom check (via `with-slot --light`):**
  `python3 tools/mfg.py with-slot --light --purpose "Verify axioms on variable-coefficient Schauder modules" -- lake exe check_axioms AnalysisBase.Holder.ParabolicInterpolation AnalysisBase.Holder.ParabolicSmoothMul PDEBase.Parabolic.ParabolicC2HolderMaximum PDEBase.Parabolic.SchauderLocalization PDEBase.Parabolic.SchauderVariableCoefficients`
  Exited `0`: `check_axioms: OK (1884 declarations)`.
- **Pre-flight & style checks:**
  `python3 tools/mfg.py preflight` exited `0` (`Pre-flight: no problems found.`, zero warnings, every Lean file under 1,000 lines and `<= 100` columns).
- **Signature check:** Verified via Python script that all 26 Lean signature blocks in
  `docs/proposals/PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS.md` match the compiled `.lean` files
  character-for-character (`BYTE_FOR_BYTE_SIGNATURE_MATCH_OK`).

## What Is Left / Caveats

- Nothing remains from Results 1–8 (`PARABOLIC-CAUCHY-HOLDER-ISOMORPHISM` is intentionally separate
  per task instructions).
- This delegated clone has no `literature/` directory, so exact page and theorem numbers for `Lad`
  and Krylov could not be checked against source PDFs and were intentionally omitted rather than
  guessed.
- The uniform factor `552` in `ParabolicC2HolderSpace.norm_mulSeparable_le` is explicit and proved,
  not optimized for sharpness.
