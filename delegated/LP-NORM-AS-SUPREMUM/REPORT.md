# LP-NORM-AS-SUPREMUM report

Done by Claude on the shared branch `feat/sonnet-lp-1`. `lake build AnalysisBase.Lp.NormAsSupremum`
passes with no errors and no warnings (apart from Mathlib's module-system note), no `sorry`.
`#print axioms` on all five theorems: `propext`, `Classical.choice`, `Quot.sound`. Not run:
`lake exe check_axioms`, `mfg.py check` (told not to).

Stated and proved (see `docs/proposals/LP-NORM-AS-SUPREMUM.md`): `integral_mul_le_eLpNorm_toReal`,
`exists_integral_mul_eq_eLpNorm_toReal` (attained for `1 ≤ p < ∞`, including `p = 1`, `f = 0`),
`exists_integral_mul_gt_eLpNorm_toReal_sub` (`p = ∞`, σ-finite), `isLUB_integral_mul_eLpNorm_toReal`,
`eLpNorm_toReal_eq_iSup_integral_mul`.

Search: Mathlib has the Hölder bound `eLpNorm_smul_le_mul_eLpNorm` (used, not re-proved) and
`eLpNorm_norm_rpow`, `MemLp.eLpNorm_eq_integral_rpow_norm` (used). No dual-norm-as-supremum result
in Mathlib, TauCeti or `lean/` for functions (`DualityMap.lean` only treats Lp elements and
`1 < p < ∞`; its pointwise lemmas live in `Monotone/PowerMap.lean` and were not imported, since the
file here also needs the case `p = 1`, so two small pointwise lemmas were reproved privately).

Source declarations used: none were ported line by line; the three source theorems
(`LpOn.iSup_integral_mul_le_norm`, `norm_le_iSup_integral_mul`, `norm_eq_iSup_integral_mul`,
`WeakConvergence.lean` 265-426, about 160 lines) were replaced by the five theorems here (348 lines
in all, including docstrings and the `p = ∞` case, which the source does not have). `NOTICE.md`
does not need a row; the porting log can record this as `generalize`.

New definitions: none. Judgments for the owner: the statements use `IsLUB`/`iSup` over `g : α → ℝ`
(not a.e.-classes), and `∫ f g` not `|∫ f g|`.

Not done: `p = ∞` without σ-finiteness (false in general); complex or vector values.
