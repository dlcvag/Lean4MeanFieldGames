# KOLMOGOROV-RIESZ Report

## Summary

Proved `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz` in `lean/AnalysisBase/Lp/KolmogorovRiesz.lean` matching the exact target signature in `Challenges/AnalysisBase/Lp/KolmogorovRiesz.lean`.

## Verification Results

All required checks pass with zero warnings or errors:

- `lake build AnalysisBase.Lp.KolmogorovRiesz Challenges.AnalysisBase.Lp.KolmogorovRiesz check_challenge check_axioms`: **PASS**
- `lake exe check_challenge Challenges/AnalysisBase/Lp/KolmogorovRiesz.json`: **PASS** (`PASS AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`)
- `lake exe check_axioms AnalysisBase.Lp.KolmogorovRiesz`: **PASS** (`check_axioms: OK (31 declarations)`)
- Source, import, structure, dependency, and 100-column checks: **PASS**

## Line Counts

| File | Lines |
|---|---|
| `delegated/KOLMOGOROV-RIESZ/source/KolmogorovRiesz.lean` | 1,995 |
| `lean/AnalysisBase/Lp/KolmogorovRiesz.lean` | 674 |

## What Mathlib and Existing Library Results Replaced

1. **Forward direction — uniform tails (`hasUniformLpTails_of_totallyBounded`, ~50 lines):**
   - Replaced the source's `UnifTight` proof (~150 lines) with a direct finite `ε/2`-net covering argument combined with `AnalysisBase.Lp.hasUniformLpTails_of_finite` from `lean/AnalysisBase/Lp/Tails.lean`.
2. **Forward direction — translation continuity (`uniformTranslation_of_totallyBounded`, ~65 lines):**
   - Replaced the source's ~350-line manual `Lᵖ` translation-continuity proof (via compactly supported continuous approximations) with Mathlib's `Continuous.compMeasurePreservingLp` (`Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean`) and `Lp.isometry_compMeasurePreserving`, reducing the `ε/3`-net argument to `dist_triangle4` inside `Lp ℝ p volume` and `Filter.biInter_mem` on `𝓝 0`.
3. **Backward direction — pointwise convolution and equicontinuity bounds (`enorm_convolution_lsmul_le`, `abs_convolution_lsmul_le`, `convolution_uniformContinuous`, ~90 lines vs. ~450 lines in source):**
   - Used `ENNReal.HolderConjugate.inv_one_sub_inv'` and Mathlib's `MeasureTheory.enorm_convolution_le` (`Mathlib/Analysis/Convolution.lean`) with conjugate exponents `(1 - p⁻¹)⁻¹` and `p` in `ℝ≥0∞`, which works uniformly for all `1 ≤ p < ∞` **including `p = 1`** (where the conjugate exponent is `∞`).
   - Deduced uniform equicontinuity of the mollified family `η.normed volume ⋆ f i` directly from the uniform `Lᵖ` translation continuity of `f` (shifting `f i` rather than `η.normed volume`), avoiding `L^q` translation continuity of the mollifier (which failed at `p = 1, q = ∞` in the source) and avoiding measurable representatives in the pointwise convolution bounds.
4. **Backward direction — uniform mollification error (`uniform_eLpNorm_normedConvolution_sub_le`, ~145 lines):**
   - Used `AnalysisBase.Lp.lintegral_Lp_lintegral_le` from `lean/AnalysisBase/Lp/MinkowskiIntegral.lean` together with Mathlib's `HasCompactSupport.convolutionExists_left`, `convolution_congr`, and `measurePreserving_sub_right`.
5. **Backward direction — tail control:**
   - Used `HasUniformLpTails p f` directly on `(Metric.closedBall 0 R)ᶜ`, eliminating `UnifTight`, `UnifIntegrable`, and the 150-line `unifBallTight_of_unifTight` reduction.

## Surprises and API Adjustments

- In the current Mathlib pin (`v4.35.0`), `eLpNorm f p μ` defaults to `∞` when `¬AEStronglyMeasurable f μ`, so `eLpNorm_add_le` and `eLpNorm_sub_le` take only `(hp : 1 ≤ p)` without `AEStronglyMeasurable` arguments, whereas `eLpNorm_eq_lintegral_rpow_enorm_toReal` and `eLpNorm_le_of_ae_bound` require an explicit `AEStronglyMeasurable` hypothesis and `eLpNorm_indicator_eq_eLpNorm_restrict` / `eLpNorm_indicator_le` take `NullMeasurableSet`.
- Shifting `f i` instead of `η.normed volume` in `convolution_uniformContinuous` allowed both the uniform sup-norm bound and uniform equicontinuity of `η.normed volume ⋆ f i` to follow from a single 15-line wrapper around `MeasureTheory.enorm_convolution_le` for all `1 ≤ p < ∞` (including `p = 1`).

## Unfinished Work

None.
