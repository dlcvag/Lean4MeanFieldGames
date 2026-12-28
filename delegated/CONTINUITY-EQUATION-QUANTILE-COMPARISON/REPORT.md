# CONTINUITY-EQUATION-QUANTILE-COMPARISON: report

File: `lean/PDEBase/FokkerPlanck/ContinuityEquationQuantile.lean` (about 440 lines). All four
results proved; no `sorry`; standard axioms only. Adapted from an existing one-dimensional proof
(Galois relation by closedness of the sublevel set, comparison by testing the interval form with
smooth steps moving at speed `V`, then letting the steepness tend to infinity).

## Statements and changes from TASK.md

* The standing hypotheses are the structure `IsDensityCurve T R V v m` of
  `ContinuityEquationIntervalForm.lean` (imported); the interval form is the new predicate
  `HasIntervalForm T v m` (the conclusion of `interval_form`, for all `C¹` `ψ` and
  `0 ≤ s ≤ t ≤ T`). Both are explicit arguments `h`, `hI` of the lemmas.
* Names: `cdf`, `clampTime`, `quantile` as proposed; Galois relation `quantile_le_iff`,
  `cdf_quantile`, bound `abs_quantile_le`, measurability `measurable_cdf`, `measurable_quantile`;
  continuity, monotonicity, boundary values `continuous_cdf`, `cdf_mono`, `cdf_of_lt`, `cdf_of_ge`;
  comparison `cdf_shift_up`, `cdf_shift_down`; `quantile_lipschitz` for all real `s, t`.
* The quantile and the distribution function are defined locally (no TauCeti); to be replaced by
  the interface restatement of the quantile function when it lands. The clamp is local either way.

## New definitions (owner approval needed)

`cdf`, `clampTime`, `quantile`, `HasIntervalForm`.

## Doubts

None known.
