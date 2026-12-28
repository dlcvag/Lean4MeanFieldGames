# Report: `FRIEDMAN-VITALI-SET`

## Summary

Stated and proved Friedman, *Foundations of Modern Analysis* (1982), Section 1.6, Theorem 1.6.1 (printed p. 14, proof p. 15): there exists a subset of `ℝ` that is not Lebesgue measurable, and in particular not Borel measurable.

## Files Created

- `lean/AnalysisBase/Lp/VitaliSet.lean` (namespace `AnalysisBase.Lp`)
- `docs/proposals/FRIEDMAN-VITALI-SET.md`
- `delegated/FRIEDMAN-VITALI-SET/REPORT.md`

## What Was Stated and Proved

1. `AnalysisBase.Lp.exists_not_nullMeasurableSet_real`:
   ```lean
   theorem exists_not_nullMeasurableSet_real :
       ∃ s : Set ℝ, ¬ NullMeasurableSet s volume
   ```
   Follows Friedman's proof (p. 15): chooses one representative in `[0, 1/2]` from each coset of `ℚ` in `ℝ` to form `F`, shows the translates `F + 1/(k + 2)` (`k : ℕ`) are pairwise disjoint subsets of `[0, 1]` with the same measure as `F` (forcing `volume F = 0` by countable additivity for `NullMeasurableSet`), and then uses the countable union of rational translates `⋃ q : ℚ, (· + q) '' F = univ` to contradict `volume (univ : Set ℝ) = ⊤`.

2. `AnalysisBase.Lp.exists_not_measurableSet_real`:
   ```lean
   theorem exists_not_measurableSet_real :
       ∃ s : Set ℝ, ¬ MeasurableSet s
   ```
   Immediate corollary of `exists_not_nullMeasurableSet_real` via `MeasurableSet.nullMeasurableSet`.

## What Mathlib or the Library Already Had

- Searched `.lake/packages/mathlib/Mathlib/MeasureTheory/` and `lean/AnalysisBase/Lp/` for Vitali non-measurable set theorems (`Vitali`, `not_nullMeasurableSet`, `not_measurableSet`).
- Mathlib has Vitali covering theorems and Vitali's convergence theorem, and translation invariance (`measurePreserving_add_right`, `measure_preimage_add_right`) and countable additivity for `NullMeasurableSet` (`measure_iUnion₀`), but no existence theorem for a non-Lebesgue-measurable (Vitali) subset of `ℝ`.
- Neither `AnalysisBase` nor any other library module contained this result.

## New Definitions

None. (Only a `private def ratDiffSetoid : Setoid ℝ` and a `private lemma exists_ratDiff_mem_Icc_half` are used internally in `VitaliSet.lean`.)

## What Is Left

Nothing. All requested results are stated and proved without `sorry`.

## Verification

- `lake build AnalysisBase.Lp.VitaliSet check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Lp.VitaliSet`: `check_axioms: OK (9 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11215 declarations in 470 modules)`, `check_axioms: OK (10376 declarations)`, `coherence: 462 notes, 0 problems`). Note that `status_edition` LaTeX build had a pre-existing failure in an unrelated file (`book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` Unicode `∞`).

## Uncertainties

None.
