# LP-MULTILINEAR-HOLDER report

Done by Claude on the shared branch `feat/sonnet-lp-1`. `lake build AnalysisBase.Lp.MultilinearHolder`
and `lake build AnalysisBase.Lp.PowerMean` pass with no errors or warnings (apart from Mathlib's
module-system note), no `sorry`. Axioms of all three theorems: `propext`, `Classical.choice`,
`Quot.sound`. Not run: `lake exe check_axioms`, `mfg.py check` (told not to).

1. `eLpNorm_finset_prod_le`, `eLpNorm_prod_le` (`MultilinearHolder.lean`, 81 lines): induction on the
   index set from Mathlib's `eLpNorm_smul_le_mul_eLpNorm` (Mathlib has no finite-product Hölder for
   `eLpNorm`; it has the `lintegral` version `ENNReal.lintegral_prod_norm_pow_le`, not used).
   Source `multilinear_holder_eLpNorm` (`MultilinearHolder.lean` line 90) used as a statement only.
2. Dilation scaling: not stated. TauCeti has `TauCeti.eLpNorm_comp_inv_smul`
   (`.lake/packages/TauCeti/TauCeti/MeasureTheory/Function/Lp/Dilation.lean`): exists in TauCeti,
   needs an interface restatement. It covers `c = r⁻¹` with `r > 0`; the case `c < 0` of the task
   (same law with `|c|`, by invariance of Haar measure under `x ↦ -x`) is not in TauCeti and was
   not proved (skipped by the rule). No `DilationScaling.lean`.
3. `integral_norm_rpow_le` (`PowerMean.lean`, 71 lines): from Mathlib's
   `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`; the source (`Jensen.lean` lines 73 and 136, not
   ported line by line) is replaced. Needs `AEStronglyMeasurable f` as well as integrability of
   `‖f‖^p`.

New definitions: none. Source declarations used as statements: `multilinear_holder_eLpNorm`,
the two `Jensen.lean` power inequalities (`LpGlobal.eLpNormGlobal_comp_smul` not ported).
