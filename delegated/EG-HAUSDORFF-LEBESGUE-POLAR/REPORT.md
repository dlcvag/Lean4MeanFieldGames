# Report: `EG-HAUSDORFF-LEBESGUE-POLAR`

## Summary

Formalized and proved Theorem 2.5 (printed p. 91) and Theorem 3.12 (printed p. 140) of Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions* (revised edition, 2015), in `lean/AnalysisBase/Lp/HausdorffLebesgue.lean` and `lean/AnalysisBase/Lp/PolarCoordinates.lean` (both in namespace `AnalysisBase.Lp`), with exact signatures documented in `docs/proposals/EG-HAUSDORFF-LEBESGUE-POLAR.md`.

## What was stated and proved

1. **`AnalysisBase.Lp.hausdorffMeasure_normalized_eq_volume`** (Evans–Gariepy Theorem 2.5, printed p. 91; `lean/AnalysisBase/Lp/HausdorffLebesgue.lean`):
   For every `n : ℕ`,
   `(volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n) • (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = volume`.
   - This identifies the exact normalization constant `α(n) / 2ⁿ` (where `α(n) = volume (B(0, 1))`) matching Evans–Gariepy's definition of `Hⁿ`, and resolves the TODO in Mathlib's `Mathlib/Geometry/Euclidean/Volume/Measure.lean` (which defines `μHE[n]` via the nonconstructive `addHaarScalarFactor volume μH[n]`).
   - The lower bound `volume ≤ (α(n) / 2ⁿ) • μH[n]` is proved via the isodiametric inequality (`private lemma isodiametric_inequality`), which in turn is proved from the Hadwiger–Ohmann Brunn–Minkowski theorem for finite lists of interior-disjoint coordinate boxes (`private lemma brunn_minkowski_boxes`).
   - The upper bound `μH[n] (B(0, 1)) ≤ 2ⁿ` is proved via Vitali's covering theorem (`Vitali.vitaliFamily`) applied to `B(0, 1)`.
   - Uniqueness of Haar measure (`Measure.isAddLeftInvariant_eq_smul`) then equates the two measures everywhere from their equality on `B(0, 1)`.

2. **`AnalysisBase.Lp.polar_coordinates_integral`** and **`AnalysisBase.Lp.polar_coordinates_ball_ae_deriv`** (Evans–Gariepy Theorem 3.12, printed p. 140; `lean/AnalysisBase/Lp/PolarCoordinates.lean`):
   For `n ≥ 1` (`[NeZero n]`) and any integrable `g : EuclideanSpace ℝ (Fin n) → ℝ`:
   - `∫ x, g x = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ∫ u : Metric.sphere 0 1, g (r • u) ∂volume.toSphere`.
   - For Lebesgue-a.e. `r > 0`, `HasDerivAt (fun s => ∫ x in Metric.ball 0 s, g x) (r ^ (n - 1) * ∫ u : Metric.sphere 0 1, g (r • u) ∂volume.toSphere) r`.
   - Stated with Mathlib's scaled sphere measure `r ^ (n - 1) * volume.toSphere`, since identifying `volume.toSphere` with `(n - 1)`-dimensional Hausdorff measure on spheres is not yet in Mathlib.

## Search of Mathlib and existing library

- `Mathlib/Geometry/Euclidean/Volume/Measure.lean` defines `μHE[d]` by scaling `μH[d]` with `addHaarScalarFactor volume μH[d]` so `μHE[d] = volume` holds by definition, leaving the identification of the constant `α(n) / 2ⁿ` as a TODO.
- `Mathlib/MeasureTheory/Constructions/HaarToSphere.lean` provides `measurePreserving_homeomorphUnitSphereProd` and the radial specialization `integral_fun_norm_addHaar`; we assembled the general non-radial polar coordinates formula and the a.e. radial derivative of ball integrals from `measurePreserving_homeomorphUnitSphereProd`, Fubini (`integral_prod_symm`), and Lebesgue differentiation (`LocallyIntegrable.ae_hasDerivAt_integral`).
- `Mathlib/MeasureTheory/Covering/Vitali.lean` provides `Vitali.vitaliFamily`, used for the upper bound `μH[n] (B(0, 1)) ≤ 2ⁿ`.

## New definitions

None public. All helper definitions (`CoordBox`, `boxUnion`, `totalVol`, `splitLeft`, `splitRight`) and helper lemmas are `private`.

## Remaining work / uncertainties

- For Theorem 3.12, the inner spherical integral uses Mathlib's `volume.toSphere` scaled by `r ^ (n - 1)` rather than `μH[n - 1]` on `sphere 0 r`, as permitted by the task instructions; identifying `volume.toSphere` with normalized `(n - 1)`-dimensional Hausdorff measure on `S^{n-1}` remains future work.

## Verification

- `lake build AnalysisBase.Lp.HausdorffLebesgue AnalysisBase.Lp.PolarCoordinates check_axioms`: passed (0 errors, 0 style warnings).
- `lake exe check_axioms AnalysisBase.Lp.HausdorffLebesgue`: `check_axioms: OK (129 declarations)`.
- `lake exe check_axioms AnalysisBase.Lp.PolarCoordinates`: `check_axioms: OK (4 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11339 declarations in 471 modules)`, `check_axioms: OK (10500 declarations)`, `coherence: 462 notes, 0 problems`).
