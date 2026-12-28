# UPSTREAM-BOUNDED-VARIATION Report

## Summary

Created all 18 upstream Mathlib definition and theorem notes for `AnalysisBase/BoundedVariation` under `docs/proposals/upstream/AnalysisBase/BoundedVariation/`:

1. `Mathlib-Bounded-Variation-On.md` (`BoundedVariationOn`, `def`)
2. `Mathlib-Bounded-Variation-On-Right-Lim.md` (`BoundedVariationOn.rightLim`, `theorem`)
3. `Mathlib-Bounded-Variation-On-Vector-Measure.md` (`BoundedVariationOn.vectorMeasure`, `def`)
4. `Mathlib-Cont-Diff-On.md` (`ContDiffOn`, `def`)
5. `Mathlib-Function-Right-Lim.md` (`Function.rightLim`, `def`)
6. `Mathlib-Has-Compact-Support.md` (`HasCompactSupport`, `def`)
7. `Mathlib-Locally-Integrable-On.md` (`MeasureTheory.LocallyIntegrableOn`, `def`)
8. `Mathlib-Measure-Mutually-Singular.md` (`MeasureTheory.Measure.MutuallySingular`, `def`)
9. `Mathlib-Measure-With-Density.md` (`MeasureTheory.Measure.withDensity`, `def`)
10. `Mathlib-Measure-With-Density-Vector.md` (`MeasureTheory.Measure.withDensityᵥ`, `def`)
11. `Mathlib-Signed-Measure-RN-Deriv.md` (`MeasureTheory.SignedMeasure.rnDeriv`, `def`)
12. `Mathlib-Signed-Measure-Singular-Part.md` (`MeasureTheory.SignedMeasure.singularPart`, `def`)
13. `Mathlib-Vector-Measure.md` (`MeasureTheory.VectorMeasure`, `structure` / `definition`)
14. `Mathlib-Vector-Measure-Integrable.md` (`MeasureTheory.VectorMeasure.Integrable`, `def`)
15. `Mathlib-Vector-Measure-Map-Range.md` (`MeasureTheory.VectorMeasure.mapRange`, `def`)
16. `Mathlib-Vector-Measure-Variation.md` (`MeasureTheory.VectorMeasure.variation`, `def`)
17. `Mathlib-E-Variation-On.md` (`eVariationOn`, `def`)
18. `Mathlib-Tsupport.md` (`tsupport`, `def`)

## Verification

- Copied `docs/proposals/upstream/` into `vault/` and ran `python3 tools/mfg.py coherence`: the missing upstream declarations count dropped from 186 to 168 (by all 18 declarations), with zero problems reported on the 18 new notes.
- Ran `python3 tools/mfg.py book --all`: the book built cleanly with zero statement or link errors.
- Restored `vault/` and `book/` so only the 18 allowed files under `docs/proposals/upstream/AnalysisBase/BoundedVariation/` and `delegated/UPSTREAM-BOUNDED-VARIATION/REPORT.md` are modified/created.
