# Report: `EG-ISODIAMETRIC`

## What was stated and proved

1. **`lean/AnalysisBase/GeometricMeasure/SteinerSymmetrization.lean`**:
   - Defined `AnalysisBase.GeometricMeasure.steinerSymmetrization` (Evans–Gariepy, Definition 2.3, p. 87) for any direction `a : EuclideanSpace ℝ (Fin n)` and any set `A : Set (EuclideanSpace ℝ (Fin n))`, using `ENNReal.ofReal |inner ℝ x a| ≤ volume {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A} / 2` together with nonemptiness of the slice.
   - Proved **Theorem 2.3(i)** (`AnalysisBase.GeometricMeasure.ediam_steinerSymmetrization_le`, p. 88) for every unit vector `‖a‖ = 1` and every set `A` (passing to `closure A` for bounded sets and handling unbounded sets directly).
   - Proved **Theorem 2.3(ii)** (`AnalysisBase.GeometricMeasure.nullMeasurableSet_and_volume_steinerSymmetrization`, p. 88) for every unit vector `‖a‖ = 1` and every Lebesgue-measurable set (`NullMeasurableSet A volume`): proves both `NullMeasurableSet (steinerSymmetrization a A) volume` and `volume (steinerSymmetrization a A) = volume A` by conjugating via a Householder linear isometry equivalence to the first coordinate axis and applying Fubini/Tonelli (`volume_preserving_piFinSuccAbove`).
2. **`lean/AnalysisBase/GeometricMeasure/Isodiametric.lean`**:
   - Proved **Theorem 2.4** (`AnalysisBase.GeometricMeasure.isodiametric_inequality`, p. 89): for every `n : ℕ` (including `n = 0`) and every set `A : Set (EuclideanSpace ℝ (Fin n))` (measurable or not, bounded or unbounded),
     `volume A ≤ ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * (Metric.ediam A / 2) ^ n`,
     by passing to `closure A`, iterating coordinate Steiner symmetrizations along all `n` axes to obtain origin symmetry, enclosing the symmetrized set in `Metric.closedBall 0 (Metric.diam Astar / 2)`, and applying `EuclideanSpace.volume_closedBall`.
3. **`docs/proposals/EG-ISODIAMETRIC.md`**:
   - Recorded proposed note names, readable statements, and exact Lean signatures for all four declarations.

## What Mathlib or the library already had

- **Lemma 2.1 (p. 85)** is already proved on `main` in `lean/AnalysisBase/Lp/HausdorffBasics.lean` (`AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero`), so it was not duplicated.
- **Lemma 2.3 (p. 87)** (region under the graph) is already proved on `main` in `lean/AnalysisBase/Lp/RegionUnderGraph.lean` (`AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph`).
- Mathlib provides `EuclideanSpace.volume_closedBall` (giving the explicit `α(n) * r^n` formula for `n ≥ 1`), `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, and `MeasureTheory.volume_preserving_piFinSuccAbove`. Mathlib does not have Steiner symmetrization or the isodiametric inequality.

## New definitions requiring owner approval

- `AnalysisBase.GeometricMeasure.steinerSymmetrization` in `lean/AnalysisBase/GeometricMeasure/SteinerSymmetrization.lean`.

## Verification

- `lake build AnalysisBase.GeometricMeasure.SteinerSymmetrization AnalysisBase.GeometricMeasure.Isodiametric check_axioms`: passed with zero errors.
- `lake exe check_axioms AnalysisBase.GeometricMeasure.SteinerSymmetrization AnalysisBase.GeometricMeasure.Isodiametric`: `check_axioms: OK (61 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11267 declarations in 471 modules)`, `check_axioms: OK (10428 declarations)`, `coherence: 462 notes, 0 problems`; pre-existing LaTeX failure in `Interval-Dirichlet-Comparison.tex` for `status_edition` unrelated to this task).
