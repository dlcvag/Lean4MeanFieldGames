# Report: `EG-EASY-CONTRACT`

## Summary

Created all 12 vault notes and 7 challenge `.lean`/`.json` pairs for the nine Evans--Gariepy results from `EG-EASY-1`. Verified that `AnalysisBase.BoundedVariation.variation` and `AnalysisBase.BoundedVariation.E` live in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` (covered by `[[Bounded-Variation]]`), so none of the 12 listed notes needed to be omitted. No files under `lean/` were modified.

## Notes and challenges written

1. `Challenges/AnalysisBase/Lp/LipschitzExtension.{lean,json}` (`solution_module`: `AnalysisBase.Lp.LipschitzExtension`)
   - `vault/AnalysisBase/Lp/Lipschitz-Extension-Into-Euclidean-Space.md` -> `AnalysisBase.Lp.exists_lipschitzWith_extension` (Evans--Gariepy, Theorem 3.1, printed p. 102)
2. `Challenges/AnalysisBase/Lp/JacobianAdjoint.{lean,json}` (`solution_module`: `AnalysisBase.Lp.JacobianAdjoint`)
   - `vault/AnalysisBase/Lp/Jacobian-Adjoint-Injective-Case.md` -> `AnalysisBase.Lp.abs_det_sq_eq_det_adjoint_comp` (Evans--Gariepy, Theorem 3.6(i), printed p. 111)
   - `vault/AnalysisBase/Lp/Jacobian-Adjoint-Surjective-Case.md` -> `AnalysisBase.Lp.abs_det_sq_eq_det_comp_adjoint` (Evans--Gariepy, Theorem 3.6(ii), printed p. 111)
3. `Challenges/AnalysisBase/Lp/LebesgueBesicovitch.{lean,json}` (`solution_module`: `AnalysisBase.Lp.LebesgueBesicovitch`)
   - `vault/AnalysisBase/Lp/Lebesgue-Besicovitch-Closed-Balls.md` -> `AnalysisBase.Lp.ae_tendsto_average_closedBall` (Evans--Gariepy, Theorem 1.32, printed p. 53)
   - `vault/AnalysisBase/Lp/Lebesgue-Points-Lp.md` -> `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow` (Evans--Gariepy, Theorem 1.33, printed p. 54)
4. `Challenges/AnalysisBase/Lp/HausdorffBasics.{lean,json}` (`solution_module`: `AnalysisBase.Lp.HausdorffBasics`)
   - `vault/AnalysisBase/Lp/Hausdorff-Content-Zero.md` -> `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero` (Evans--Gariepy, Lemma 2.1, printed p. 85)
   - `vault/AnalysisBase/Lp/Hausdorff-Measure-Zero-Is-Counting.md` -> `AnalysisBase.Lp.hausdorffMeasure_zero_eq_count` (Evans--Gariepy, Theorem 2.2(i), printed p. 84)
   - `vault/AnalysisBase/Lp/Hausdorff-Measure-Above-Dimension-Vanishes.md` -> `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_lt` (Evans--Gariepy, Theorem 2.2(iii), printed p. 84; includes `restates_mathlib: "Real.hausdorffMeasure_of_finrank_lt"`)
5. `Challenges/AnalysisBase/Lp/RegionUnderGraph.{lean,json}` (`solution_module`: `AnalysisBase.Lp.RegionUnderGraph`)
   - `vault/AnalysisBase/Lp/Region-Under-Graph-Null-Measurable.md` -> `AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph` (Evans--Gariepy, Lemma 2.3, printed p. 87)
6. `Challenges/AnalysisBase/Lp/DecompositionNonnegative.{lean,json}` (`solution_module`: `AnalysisBase.Lp.DecompositionNonnegative`)
   - `vault/AnalysisBase/Lp/Nonnegative-Function-Indicator-Series.md` -> `AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator` (Evans--Gariepy, Theorem 1.12, printed p. 19)
7. `Challenges/AnalysisBase/BoundedVariation/IsoperimetricInequalities.{lean,json}` (`solution_module`: `AnalysisBase.BoundedVariation.IsoperimetricInequalities`)
   - `vault/AnalysisBase/BoundedVariation/Isoperimetric-Inequality.md` -> `AnalysisBase.BoundedVariation.isoperimetric_inequality` (Evans--Gariepy, Theorem 5.11(i), printed p. 217; links to `[[Bounded-Variation]]`)
   - `vault/AnalysisBase/BoundedVariation/Relative-Isoperimetric-Inequality.md` -> `AnalysisBase.BoundedVariation.relative_isoperimetric_inequality` (Evans--Gariepy, Theorem 5.11(ii), printed p. 217; links to `[[Bounded-Variation]]`)

## Results left out

- **`lean/AnalysisBase/Lp/ApproximateLimits.lean` (Definition 1.27 and Theorem 1.36, printed pp. 56--57):** Already excluded by `TASK.md` because `AnalysisBase.Lp.HasApproxLimit` is defined outside `Spec/` and awaits owner approval.
- **Unnoted helper/corollary declarations:** `exists_lipschitzWith_extension_euclideanSpace` (in `LipschitzExtension.lean`, noted in `TASK.md` as needing no note of its own) and `hausdorffMeasure_zero_finset` (helper in `HausdorffBasics.lean`) were omitted from `theorem_names` so challenge targets match vault notes one-for-one.
- None of the 7 modules in `packet.toml` needed to be omitted: `variation` and `E` are defined in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`, which is a `Spec/` module.

## Challenge modules built

Built sequentially, one at a time, with `lake build <module>` (without compiling `lean/` or running `mfg.py check` / `mfg.py refresh`):

- `Challenges.AnalysisBase.Lp.LipschitzExtension`
- `Challenges.AnalysisBase.Lp.JacobianAdjoint`
- `Challenges.AnalysisBase.Lp.LebesgueBesicovitch`
- `Challenges.AnalysisBase.Lp.HausdorffBasics`
- `Challenges.AnalysisBase.Lp.RegionUnderGraph`
- `Challenges.AnalysisBase.Lp.DecompositionNonnegative`
- `Challenges.AnalysisBase.BoundedVariation.IsoperimetricInequalities`

All 7 compiled cleanly, and all 12 target signatures were verified token-for-token against their solution modules along with `book.check_statement`, `mfg.import_problems`, and `mfg.source_problems`.

## Uncertainties and surprises

1. **Polar decomposition theorem number in the revised 2015 edition.** `docs/proposals/EG-EASY-1.md` and the module docstring of `lean/AnalysisBase/Lp/JacobianAdjoint.lean` refer to polar decomposition as Theorem 3.3 (its number in the 1992 first edition); checking printed pp. 109--110 of the 2015 revised edition confirmed `TASK.md`'s note that polar decomposition is **Theorem 3.5** (with the Jacobian defined in Definition 3.4 on printed p. 111). Both Jacobian notes record Theorem 3.5 and Definition 3.4.
2. **`restates_mathlib` on `Hausdorff-Measure-Above-Dimension-Vanishes.md`.** `hausdorffMeasure_eq_zero_of_lt` specializes `Real.hausdorffMeasure_of_finrank_lt` from a finite-dimensional real normed space `E` to `EuclideanSpace ℝ (Fin n)` by a one-line call. Following the same pattern as `vault/AnalysisBase/Lp/Holder-Inequality.md` (`restates_mathlib: "MeasureTheory.eLpNorm_smul_le_mul_eLpNorm"`), we included `restates_mathlib: "Real.hausdorffMeasure_of_finrank_lt"` and documented the specialization in `Fidelity`.
