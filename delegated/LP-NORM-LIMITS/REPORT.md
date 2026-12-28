# LP-NORM-LIMITS report

Done by Claude on the shared branch `feat/sonnet-lp-1`.

Item 1 (limit of `‖f‖_p` as `p → ∞`): not stated. TauCeti has it:
`TauCeti.tendsto_eLpNorm_atTop` in
`.lake/packages/TauCeti/TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean` (finite measure,
`AEStronglyMeasurable f`, exponent `p : ℝ≥0` along `atTop`, values in `ℝ≥0∞`, so the case of
essential supremum `∞` and `μ = 0` are covered). Exists in TauCeti, needs an interface restatement.
No `NormLimit.lean` was created.

Item 2 (Scheffé): `lean/AnalysisBase/Lp/Scheffe.lean`, theorems `scheffe_lemma` and
`scheffe_lemma_eLpNorm`. Any measure, normed-group values (more general than the source). Neither
Mathlib, TauCeti nor `lean/` had it (searched `Scheff`, dominated convergence with variable
dominators; Mathlib's `tendsto_Lp_of_tendsto_ae` needs uniform integrability and tightness). The
Brezis-Lieb lemma `brezisLieb` in `AeLimits.lean` needs `p > 1` (and
`tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto` likewise), so the case `p = 1` does not
follow from it; the proof is Fatou's lemma applied to `‖f n‖ + ‖g‖ - ‖f n - g‖` (a new proof, not
the source's dominated-convergence one).

Build: `lake build AnalysisBase.Lp.Scheffe` passes, no errors or warnings (apart from Mathlib's
module-system note), no `sorry`. Axioms of both theorems: `propext`, `Classical.choice`,
`Quot.sound`. Not run: `lake exe check_axioms`, `mfg.py check` (told not to).

Source declaration used: `EgorovLusinScheffe.scheffe_lemma` (line 115) as a statement only (its
proof was not used). Lines: source file 331 (Scheffé part about 60); new file 146.
No new definitions.
