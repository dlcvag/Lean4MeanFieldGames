# Report: `PHO-C1-WEAK-DERIVATIVE-OPEN`

Clean-room attestation: This implementation was written independently from the mathematical specification, cited references, Mathlib, and existing Lean4MFG modules, without opening, cloning, fetching, searching, or consulting `na0b/phigherorder-lean` (commit `9ae7a4c`), its blueprint, or its Lean code.

## Summary of What Was Stated and Proved

All five requested groups of results (30 public theorems, zero `sorry`, 512 lines) are implemented and proved in `lean/AnalysisBase/Sobolev/OpenClassicalWeak.lean` (namespace `AnalysisBase.Sobolev.OpenWeak`), and proposed statements with vault note suggestions are written in `docs/proposals/PHO-C1-WEAK-DERIVATIVE-OPEN.md`:

0. **Extension and support helpers (`Section 0`):**
   - `contDiff_of_contDiffOn_of_tsupport_subset`: extends `ContDiffOn ℝ n φ U` (on open `U` with `tsupport φ ⊆ U`) to global `ContDiff ℝ n φ` without introducing a cutoff.
   - `tsupport_fderiv_subset`, `tsupport_fderiv_apply_subset`, `gradient_eq_zero_of_notMem_tsupport`, `tsupport_gradient_subset`, and `hasCompactSupport_gradient`.
1. **Classical `C¹` functions on an open set `U` have weak derivatives (`Section 1`):**
   - `OpenWeak.hasWeakDerivOn_of_contDiffOn` (`lean/AnalysisBase/Sobolev/OpenWeak.lean`) already proves full Fréchet `HasWeakDerivOn` for `ContDiffOn ℝ 1 u U`.
   - `hasWeakDirDerivOn_of_contDiffOn` and `boxHasWeakDerivOn_of_contDiffOn` expose thin wrappers for `OpenWeak.HasWeakDirDerivOn` and `BoxSobolev.HasWeakDerivOn` (using `OpenWeakBoxBridge.HasWeakDirDerivOn.hasWeakDerivOn`), strengthening `BoxSobolev.hasWeakDerivOn_of_contDiff` (`BoxSobolevTimeTrace.lean`) from global `C^∞` regularity to `ContDiffOn ℝ 1` on `U`.
2. **Bilinear and inner-product integration by parts on `U` (`Section 2`):**
   - `integrableOn_bilinear_fderiv_left_of_contDiffOn`, `integrableOn_bilinear_fderiv_right_of_contDiffOn` (integrability certificates).
   - `setIntegral_bilinear_fderiv_left_eq_neg_right_of_contDiffOn` (continuous bilinear pairing `B : F →L[ℝ] G →L[ℝ] W`).
   - `setIntegral_inner_fderiv_left_eq_neg_right_of_contDiffOn` (real inner-product specialization via `innerSL ℝ`).
3. **Gradient integration by parts on `U` (`Section 3`):**
   - `integrableOn_smul_gradient_of_contDiffOn`, `integrableOn_gradient_smul_of_contDiffOn`.
   - `setIntegral_smul_gradient_eq_neg_of_contDiffOn` and the `IsTestOn U φ` specialization `setIntegral_smul_gradient_eq_neg_of_isTestOn`.
4. **Vanishing integral of a derivative for compactly supported `C¹` functions (`Section 4`):**
   - `integral_fderiv_eq_zero_of_hasCompactSupport` and `integral_gradient_eq_zero_of_hasCompactSupport`.
5. **Affine and dilation pullbacks of test functions (`Section 5`):**
   - General invertible continuous linear maps `A : E ≃L[ℝ] E` translated by `x₀ : E`: `contDiff_comp_affineInv`, `hasCompactSupport_comp_affineInv`, `tsupport_comp_affineInv`, `tsupport_comp_affineInv_subset`, `isTestOn_comp_affineInv`, `fderiv_comp_affineInv`, `fderiv_eq_fderiv_comp_affineInv`, and `gradient_eq_adjoint_gradient_comp_affineInv`.
   - Dilation specializations (`r ≠ 0`, `y ↦ φ (r⁻¹ • (y - x₀))`): `isTestOn_comp_dilation`, `tsupport_comp_dilation`, `fderiv_comp_dilation` (no `r ≠ 0` hypothesis needed), and `gradient_eq_smul_gradient_comp_dilation`.

## Generalizations Beyond the Brief

- **Spaces and measures:** Instead of restricting to `EuclideanSpace ℝ (Fin n)` with `volume`, all integration-by-parts and vanishing-integral theorems work on an arbitrary finite-dimensional real normed or inner-product space `E` with an arbitrary additive Haar measure `μ` (`[μ.IsAddHaarMeasure]`), and all `IntegrableOn` certificates hold on arbitrary real normed or Hilbert spaces (`CompleteSpace E` for gradients) with any locally finite measure `[IsFiniteMeasureOnCompacts μ]`.
- **Target spaces and bilinear pairings:** Vector-field IBP holds for an arbitrary continuous bilinear map `B : F →L[ℝ] G →L[ℝ] W` between arbitrary real normed spaces, and `integral_fderiv_eq_zero_of_hasCompactSupport` holds for any real normed space `F`.
- **Test-function regularity:** `setIntegral_smul_gradient_eq_neg_of_contDiffOn` assumes only `ContDiffOn ℝ 1 φ U` with `HasCompactSupport φ` and `tsupport φ ⊆ U` rather than `C^∞` (`IsTestOn U φ`), with `setIntegral_smul_gradient_eq_neg_of_isTestOn` as an immediate corollary.
- **Affine pullbacks:** Section 5 handles arbitrary `A : E ≃L[ℝ] E` in addition to dilations `r ≠ 0`, and `fderiv_comp_dilation` requires no `r ≠ 0` assumption (in Lean `0⁻¹ = 0`).

## What Mathlib, TauCeti, and the Library Already Had

- **Lean4MFG library:**
  - `AnalysisBase.Sobolev.OpenWeak` (`hasWeakDerivOn_of_contDiffOn`, `HasWeakDerivOn`, `HasWeakDirDerivOn`, `IsTestOn`) already proves Result 1's full Fréchet weak-derivative statement for `ContDiffOn ℝ 1` on open sets.
  - `AnalysisBase.Sobolev.OpenWeakBoxBridge` (`HasWeakDirDerivOn.hasWeakDerivOn`) provides the direct bridge to `BoxSobolev.HasWeakDerivOn`.
- **Mathlib:** Global bilinear and scalar-smul integration by parts (`MeasureTheory.integral_bilinear_fderiv_right_eq_neg_left_of_integrable`, `MeasureTheory.integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`), support lemmas (`fderiv_of_notMem_tsupport`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.comp_homeomorph`, `tsupport_comp_eq_preimage`), integrability (`Continuous.integrable_of_hasCompactSupport`), gradient and inner-product duality (`innerSL`, `gradient`, `inner_gradient_left`, `ext_inner_right`, `ContinuousLinearMap.adjoint_inner_left`, `gradient_const`).
- **TauCeti:** Not needed; nothing imported or used.
- **Bibliography:** Used existing keys `evansPartialDifferentialEquations2010` and `GilTru` in `bibliography/mfgv10_nn.bib`; no new entries needed (`bibliography/proposed.bib` left untouched).

## What Is Left and New Definitions

- **What is left:** Nothing; all 5 items requested in `TASK.md` are stated and proved cleanly.
- **New public definitions:** None. All new symbols introduced are `theorem`s using existing definitions, plus 5 `private` helpers (`continuous_bilinear_of_tsupport_subset`, `hasCompactSupport_bilinear_of_tsupport_subset`, `integrable_bilinear_of_tsupport_subset`, `affineInvHomeomorph`, `dilationEquiv`).
- **Uncertainties:** None. Note that `OpenClassicalWeak.lean` imports `Mathlib` without `module` to match `OpenWeak.lean`, `OpenWeakBoxBridge.lean`, and the rest of `AnalysisBase/Sobolev`, triggering only the repository-standard `consider adding module to the start of this file` compiler notice.

## Verification

Per `AGENTS.md`, full `python3 tools/mfg.py check` is not run on a branch on this machine (it is run on landing); instead we ran `preflight`, the slot-guarded module build and axiom check, and read-only source/import/structure scans:

- `python3 tools/mfg.py preflight`: exited `0` (`Pre-flight: no problems found.`).
- `python3 tools/mfg.py with-slot --light --purpose "Rebuild and axiom-check OpenClassicalWeak" -- sh -c 'lake build AnalysisBase.Sobolev.OpenClassicalWeak check_axioms && lake exe check_axioms AnalysisBase.Sobolev.OpenClassicalWeak'`: exited `0`, `Build completed successfully (9056 jobs).`, `check_axioms: OK (106 declarations)`, zero errors and zero non-module-system warnings in `lean/AnalysisBase/Sobolev/OpenClassicalWeak.lean`.
- Read-only scans (`mfg.source_problems(r)`, `mfg.import_problems(r)`, `mfg.structure_problems(r)`): all returned `[]`.
- Forbidden-token grep (`sorry|axiom |native_decide|unsafe|extern|implemented_by|macro|syntax|elab|run_cmd|#eval|import Lean|debug\.`) on `lean/AnalysisBase/Sobolev/OpenClassicalWeak.lean`: zero matches; `wc -l`: `512` lines.
- Proposal verbatim check script on `docs/proposals/PHO-C1-WEAK-DERIVATIVE-OPEN.md`: `VERBATIM_OK: 31 blocks, 30 declarations matched.`
