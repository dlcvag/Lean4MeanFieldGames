# Refactoring and Mathlib-Replacement Candidates

This catalog feeds the refactoring pass scheduled alongside the next Mathlib upgrade
(`plan.md` §12). It records **candidates only** — no Lean files were modified on this branch.

## Scope and Snapshot Metadata

- **Scout branch base:** `work/REFACTOR-SCOUT` (`0677451`, Mathlib `56a005855ea1`, 48 files in
  `lean/`, 14,511 lines, 0 files over 1,000 lines).
- **Live `main` surveyed:** `8f922cbeff7b` (Mathlib `074063781836`, 120 files in `lean/` totaling
  46,806 lines, plus 23 files in `examples/FerreiraGomesUcer2025/lean/` totaling 5,960 lines).
- **Unlanded branches surveyed:** all 38 active `work/*` branches reported by
  `python3 tools/mfg.py watch` (59 new or modified `lean/` files, ~34,900 lines).
- **Mathlib verification:** every Mathlib replacement cited in §§2 and 4 was verified in
  `.lake/packages/mathlib/Mathlib` against **both** pins (`074063781836` on live `main` and
  `56a005855ea1` on `work/REFACTOR-SCOUT`).
- **Location tags:** `[main]` denotes `lean/` on live `main` (`8f922cbeff7b`); entries already
  present at `0677451` are noted where relevant. `[work/<ID>]` denotes an unlanded delegated
  branch.

### Summary of Expected Line Savings

| Category | Entries | Gross duplicated / replaceable lines | Net estimated line saving |
|---|---:|---:|---:|
| §1. Lemmas proved more than once | 16 clusters | ~4,650 lines | **~2,850 lines** (plus ~240 in `examples/`) |
| §2. Private helpers duplicating pinned Mathlib | 12 items | ~495 lines | **~390 lines** |
| §3. Files over 1,000 lines (split + dedup plans) | 13 files (>1,000L) + 10 watch-list (967–999L) | 16,212 lines across 13 files | Drops **all 13 files** below 1,000 lines |
| §4. Proofs substantially shortened by Mathlib | 10 items | ~2,010 lines | **~685 lines** (non-overlapping with §§1–2) |
| **Total (`lean/` library)** | | | **~3,925 lines** |

---

## 1. Lemmas Proved More Than Once

Entries are ordered roughly by net library line saving and impact on oversized (>1,000-line) files.

### 1.1. 1D Test-Primitive, Du Bois-Reymond (`w' = 0 ⇒ const` a.e.), and AC Representative on `(a, b)`

- **Declarations:**
  - Bump-normalized midpoint test function (`bumpIntervalMid`, `tsupport_normBumpIntervalMid_subset`,
    `integral_normBumpIntervalMid` / `stdBump1D`, `normBump1D`, `integral_normBump1D`): proved **6
    times**.
  - Zero-integral smooth test primitive on `(a, b)` (`exists_test_primitive_Ioo` /
    `exists_contDiff_hasCompactSupport_deriv_eq` / `interval_test_primitive`): proved **7 times**.
  - Vanishing weak derivative implies a.e. constant (`ae_eq_const_of_weakDeriv_zero_Ioo` /
    `ae_eq_const_of_integral_mul_deriv_eq_zero` / `interval_ae_eq_const`): proved **6 times**.
  - Absolutely continuous representative from weak derivative (`exists_ac_rep_of_weakDeriv_Ioo` /
    `sobolev_one_variable_absolutelyContinuous`): proved **4 times**.
  - Bounded continuous multiplier helpers on `(a, b)` (`memLp_mul_continuousOn_Ioo`,
    `memLp_of_continuousOn_Ioo`, `integrable_mul_continuousOn_Ioo`): proved **5 times**.
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/SobolevLines.lean:123–283` (161 lines; `sobolev_one_variable_absolutelyContinuous` is already public at `:237`, while `exists_contDiff_hasCompactSupport_deriv_eq` `:123–166` and `ae_eq_const_of_integral_mul_deriv_eq_zero` `:189–235` are `private`).
  - `[work/BV-SECTIONAL-BRIDGE]` `lean/AnalysisBase/BoundedVariation/SectionalBridge.lean:324–455` (`interval_test_primitive` `:324–386`, `interval_ae_eq_const` `:388–455`, 132 lines).
  - `[work/INTERVAL-EXTENSION-DENSITY]` `lean/AnalysisBase/Sobolev/IntervalExtension.lean:45–68, 151–291` (165 lines).
  - `[work/INTERVAL-SOBOLEV-EMBEDDING]` `lean/AnalysisBase/Sobolev/IntervalEmbedding.lean:36–193, 202–277` (234 lines).
  - `[work/INTERVAL-SOBOLEV-CALCULUS]` `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:44–253` (210 lines).
  - `[work/INTERVAL-CHAIN-PRODUCTS]` `lean/AnalysisBase/Sobolev/IntervalChainProducts.lean:40–248` (209 lines).
  - `[work/INTERVAL-DIRICHLET]` `lean/PDEBase/Elliptic/IntervalDirichlet.lean:46–128` (`integrable_mul_continuousOn_Ioo`, `bumpIntervalMid`, `exists_test_primitive_Ioo`, 83 lines).
- **Replacement:** Expose a small shared module `lean/AnalysisBase/Sobolev/IntervalBase.lean`
  exporting `bumpIntervalMid`, `exists_test_primitive_Ioo`, `ae_eq_const_of_weakDeriv_zero_Ioo`,
  `exists_ac_rep_of_weakDeriv_Ioo`, `memLp_mul_continuousOn_Ioo`, and
  `integrable_mul_continuousOn_Ioo`, and import it from `SobolevLines`, `SectionalBridge`, all
  `Interval*` modules, and `IntervalDirichlet`.
- **Expected saving:** **~765 lines** (replaces ~1,035 lines of copies with ~270 lines in
  `IntervalBase.lean`, while immediately dropping `SobolevLines.lean`, `SectionalBridge.lean`,
  `IntervalExtension.lean`, and `IntervalEmbedding.lean` by 115–220 lines each).

### 1.2. Friedrichs Bump-Mollifier $L^p$ Convergence (`‖ρ_ε ⋆ f - f‖_{L^p} → 0`) and 1D Convolution Tower

- **Declarations:**
  - `shrinkingBump1D`, `tendsto_shrinkingBump1D_rOut`, `eLpNorm_normed_Bump_one`,
    `eLpNorm_normedConvolution_le` / `memLp_and_eLpNorm_normedConvolution_le`,
    `normedConvolution_sub_eq`, `tsupport_normed_convolution_subset_cthickening`,
    `tendsto_eLpNorm_normedConvolution_sub_of_continuous` (90L × 2),
    `tendsto_eLpNorm_normedConvolution_sub` (54L × 2),
    `deriv_convolution_eq_convolution_weakDeriv` (44L + 41L) — copied verbatim between two
    `Interval*` files, and duplicating `line_convolution_weak_derivative` in the same file.
  - Multi-dimensional Friedrichs bump-convolution $L^p$ / $L^1$ error estimate:
    `uniform_eLpNorm_normedConvolution_sub_le` (`KolmogorovRiesz.lean`),
    `exists_contDiffBump_lintegral_convolution_sub_le` (`Coarea.lean`), and `mollifier_tendsto_lp`
    + `stdBump` + `stdMollifier_props` (`Mollification.lean`).
- **Files:**
  - `[work/INTERVAL-EXTENSION-DENSITY]` `lean/AnalysisBase/Sobolev/IntervalExtension.lean:861–1114` (254 lines).
  - `[work/INTERVAL-SOBOLEV-CHARACTERIZATIONS]` `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:498–751` (254 lines; also duplicates public `line_convolution_weak_derivative` at `:353–389`).
  - `[main]` `lean/AnalysisBase/BoundedVariation/Coarea.lean:1306–1434` (`exists_contDiffBump_lintegral_convolution_sub_le`, 129 lines).
  - `[main]` `lean/AnalysisBase/Lp/KolmogorovRiesz.lean:255–399` (`uniform_eLpNorm_normedConvolution_sub_le`, 145 lines; already on `0677451`).
  - `[work/LP-MOLLIFICATION]` `lean/AnalysisBase/Lp/Mollification.lean:234–498` (`mollifier_tendsto_lp`, `stdBump`, `stdMollifier_props`, 265 lines).
- **Replacement:** Make `AnalysisBase.Lp.Mollification` (generalized to any finite-dimensional real
  normed space with `IsAddHaarMeasure`, or specialized to both `EuclideanSpace ℝ (Fin d)` and `ℝ`)
  the single source for `ContDiffBump` $L^p$ mollification convergence and support thickening, and
  reuse `IntervalCharacterizations.line_convolution_weak_derivative` for weak derivatives of 1D
  convolutions.
- **Expected saving:** **~510 lines** (`~250` lines from deduplicating `IntervalExtension` against
  `IntervalCharacterizations` + `line_convolution_weak_derivative`, `~115` lines in `Coarea.lean`,
  and `~145` lines by unifying `KolmogorovRiesz` and `Mollification` translation/mollifier bounds).

### 1.3. BV Vector Riesz–Markov–Kakutani Lift and Sharp-Gradient Representation Tower

- **Declarations:** `compact_cutoff`, `measure_compact_eq_zero`, `measure_eq_zero_of_test`,
  `smoothFields`, `integrable_mul_coord`, `integrable_mul_div`, `div_add`, `div_smul`,
  `smoothFunctional`, `smoothFunctional_bound_one`, `smoothFunctional_bound`,
  `exists_bvFunctional`, `Ball`, `LiftSpace`, `liftField`, `liftLinear`, `liftLinear_injective`,
  `norm_le_of_lift_nonneg`, `positive_lift`, `compactPositive`, `finite_positive_riesz`,
  `lifted_riesz`, `lifted_density`, `integral_withDensity_vector`, `hasBVGradient_restrict`,
  `div_scalar_single`, `scalar_single_field`, `exists_sharp_gradient` (28 private declarations
  copied near-verbatim).
- **Files:**
  - `[main]` `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean:137–830` (~520 lines of
    private infrastructure).
  - `[main]` `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean:102–624` (~355 lines of
    copied private infrastructure; file is 999 lines total).
- **Replacement:** Export `exists_sharp_gradient` (or a dedicated internal module
  `lean/AnalysisBase/BoundedVariation/RieszLift.lean`) from `DerivativeInterface.lean` and import it
  into `WeakApproximation.lean`.
- **Expected saving:** **~345 lines** (drops `WeakApproximation.lean` from 999 lines to ~654 lines).

### 1.4. Periodic Cell Coordinate-Fubini and Integration by Parts (`C^∞` vs `C¹`)

- **Declarations:**
  - `integral_pi_partialDeriv_eq_zero` / `integral_pi_partialDeriv_eq_zero_c1` (187L + 187L + 135L)
  - `integral_partialDeriv_eq_zero` / `integral_partialDeriv_eq_zero_c1` (30L + 28L + 22L)
  - `periodic_cell_integration_by_parts` / `periodic_cell_integration_by_parts_c1` (30L + 21L + 18L)
- **Files:**
  - `[main]` `lean/AnalysisBase/Domains/TorusModel.lean:303–569` (267 lines, stated for `ContDiff ℝ ∞`; already on `0677451`).
  - `[main]` `lean/AnalysisBase/Sobolev/CylinderGreen.lean:166–401` (236 lines, re-proved privately for `ContDiff ℝ 1`; already on `0677451`).
  - `[main]` `lean/AnalysisBase/Sobolev/TorusChainRule.lean:140–314` (175 lines, re-proved privately for `ContDiff ℝ 1`).
- **Replacement:** Weaken the smoothness hypothesis in `Domains/TorusModel.lean` from
  `ContDiff ℝ (⊤ : ℕ∞)` to `ContDiff ℝ 1` (keeping `ContDiff ℝ ∞` corollaries if needed via
  `hf.of_le le_top`, which does not affect `Spec/` or `Interface/`), and call `TorusModel` directly
  from `CylinderGreen.lean` and `TorusChainRule.lean`.
- **Expected saving:** **~405 lines** (~230 lines in `CylinderGreen.lean` and ~175 lines in
  `TorusChainRule.lean`, dropping `TorusChainRule.lean` from 967 to ~792 lines).

### 1.5. Convex `EReal` Supremum-Sum, Perturbation, and Ball-Bound Subdifferential Helpers

- **Declarations:**
  - `iSup_add_iSup_of_ne_bot` (111L + 113L)
  - `subdifferential_zero_nonempty_of_bdd_ball` (106L + 110L)
  - `perturbation_integrand_eq` (20L + 21L)
  - `coe_sub_coe_sub_self` (14L + 15L) and `coe_sub_iInf` (16L + 17L)
  - `conjugate_ne_bot` (already **public** in `Convex/Conjugate.lean:45`, re-proved privately 3
    times) and `conjugate_antitone` (already **public** in `Convex/Conjugate.lean:65`, re-proved
    privately in `Biconjugation.lean:147`).
- **Files:**
  - `[main]` `lean/AnalysisBase/Convex/Calculus.lean:46–233, 331–436` (294 lines; file is 1,003 lines; already on `0677451`).
  - `[main]` `lean/AnalysisBase/Convex/FenchelRockafellar.lean:36–55, 119–284, 426–535` (296 lines; already on `0677451`).
  - `[main]` `lean/AnalysisBase/Convex/Biconjugation.lean:122–158` (`conjugate_ne_bot`, `conjugate_antitone`, 37 lines; already on `0677451`).
  - `[main]` `lean/AnalysisBase/Convex/Conjugate.lean:45–75` (canonical public `conjugate_ne_bot`, `conjugate_antitone`).
- **Replacement:** Import `Convex/Conjugate.lean` in `Biconjugation`, `FenchelRockafellar`, and
  `Calculus`; export `iSup_add_iSup_of_ne_bot`, `coe_sub_coe_sub_self`, `coe_sub_iInf`,
  `perturbation_integrand_eq`, and `subdifferential_zero_nonempty_of_bdd_ball` from
  `FenchelRockafellar.lean` (or a small `Convex/ERealHelpers.lean`) and reuse in `Calculus.lean`.
- **Expected saving:** **~310 lines** (drops `Convex/Calculus.lean` from 1,003 lines to ~709 lines).

### 1.6. BV Test-Field Divergence, Pairing Continuity, LSC, and Exhaustion Helpers

- **Declarations:**
  - `continuous_div` (5 files × ~8L), `div_eq_zero_of_notMem_tsupport` (5 files × ~7L),
    `hasCompactSupport_div` (2 files × ~6L), `integrable_div` (2 files), `div_scalar_single` (3
    files × ~18L)
  - `integral_mul_div_eq_compact` (3 files × ~12L), `tendsto_pairing` (3 files × ~36L = 108L),
    `integral_mul_div` / `integral_mul_div_of_contDiff` (3 files × ~47L = 141L),
    `integral_div_eq_zero` (2 files)
  - `variation_lowerSemicontinuous_priv` (2 files × ~16L; duplicates public
    `VariationBasic.lean` LSC) and `variation_le_lintegral_fderiv_norm` (already **public** in
    `VariationDensity.lean:158`, re-proved privately in `Coarea.lean:523–540`)
  - `compact_cutoff` (4 files × ~18L: `DerivativeInterface`, `WeakApproximation`, `BoxCompactness`,
    `Coarea`)
  - `openExhaustion`, `openExhaustion_subset`, `monotone_openExhaustion`, `exists_subset_openExhaustion`,
    `iUnion_openExhaustion` (`BoxCompactness.lean:157–203` and `Coarea.lean:542–631`)
- **Files:**
  - `[main]` `lean/AnalysisBase/BoundedVariation/Coarea.lean:36–183, 504–631` (276 lines).
  - `[main]` `lean/AnalysisBase/BoundedVariation/BoxCompactness.lean:38–203` (166 lines).
  - `[main]` `lean/AnalysisBase/BoundedVariation/SobolevInequalities.lean:35–98` (64 lines).
  - `[main]` `lean/AnalysisBase/BoundedVariation/VariationAlgebra.lean:35–130`,
    `VariationDensity.lean:35–175`, `VariationBasic.lean`, `Examples.lean`.
- **Replacement:** Consolidate smooth vector-field divergence, compact pairing, IBP, and compact/open
  exhaustion lemmas in `BoundedVariation/VariationBasic.lean` and `VariationDensity.lean`, and
  import them into `Coarea`, `BoxCompactness`, `SobolevInequalities`, and `VariationAlgebra`.
- **Expected saving:** **~330 lines** (~190 lines from `Coarea.lean`, ~110 lines from
  `BoxCompactness.lean`, ~30 lines from `SobolevInequalities.lean`).

### 1.7. Cylinder Spatial-Slice Weak Derivatives and Torus Translation-Modulus Helpers

- **Declarations:**
  - `ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv` (49L in `CylinderRellich.lean:239–287`;
    **already public** in `CylinderPoincare.lean:43–91`!)
  - `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` (39L in `CylinderRellich.lean:288–326`; **already
    public** in `CylinderPoincare.lean:121–167`!)
  - `lintegral_rpow_enorm_eq_ofReal_norm_rpow` (9L in `CylinderRellich.lean:167–175` vs
    `CylinderPoincare.lean:169–177`)
  - `norm_sub_le_integral_norm_deriv` (11L in `CylinderRellich.lean:52–62` vs **public**
    `TorusPoincare.lean:34–45`)
  - `translation_quotient_section`, `translation_quotient_add`, `norm_fderiv_le_sum`,
    `smooth_enorm_translate_sub_le`, `smooth_translation_power`, `torus_translation_power`,
    `exists_torus_kernel` (`CylinderRellich.lean:40–45, 73–238, 727–747` vs `[work/TORUS-RELLICH]`
    `TorusRellich.lean`, ~145 lines duplicated).
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/CylinderRellich.lean:40–326, 727–747` (1,278 lines total).
  - `[main]` `lean/AnalysisBase/Sobolev/CylinderPoincare.lean:43–177`.
  - `[main]` `lean/AnalysisBase/Sobolev/TorusPoincare.lean:34–45`.
  - `[work/TORUS-RELLICH]` `lean/AnalysisBase/Sobolev/TorusRellich.lean:38–225`.
- **Replacement:** Import `CylinderPoincare`, `TorusPoincare`, and `TorusRellich` (exposing
  `torus_translation_power` and `exists_torus_kernel` from `TorusRellich.lean`) into
  `CylinderRellich.lean`.
- **Expected saving:** **~235 lines** in `CylinderRellich.lean` (dropping it from 1,278 to ~1,043
  lines before any module split).

### 1.8. Diagonal Weak-Subsequence Extraction and Approximation Lemma

- **Declarations:** `weak_subsequence_diagonal` (45L × 2),
  `exists_weak_subsequence_of_approximations` (63L × 2), `eLpNorm_one_eq_ofReal_integral_abs`
  (7L × 2).
- **Files:**
  - `[main]` `lean/AnalysisBase/Lp/DunfordPettis.lean:30–145` (116 lines; already on `0677451`).
  - `[work/LP-BITING-YOUNG]` `lean/AnalysisBase/Lp/BitingYoung.lean:35–151` (117 lines; file is
    1,001 lines).
- **Replacement:** Make `weak_subsequence_diagonal` and
  `exists_weak_subsequence_of_approximations` public in `AnalysisBase.FunctionalAnalysis` (e.g.
  `ReflexiveExtraction.lean`) or `AnalysisBase.Lp.DunfordPettis`, and import in `BitingYoung.lean`.
- **Expected saving:** **~115 lines** (drops `BitingYoung.lean` from 1,001 lines to ~886 lines).

### 1.9. Box Coordinate-Slice FTC, Integration by Parts, and `Fin.insertNth` Helpers

- **Declarations:**
  - `box_integral_partialDeriv_aux` (41L in `BoxGreen.lean`, 40L in `BoxReflection.lean`)
  - `box_integration_by_parts_aux` (36L in `BoxGreen.lean`, 25L in `BoxReflection.lean`)
  - `continuousOn_of_contDiffAt_one` (4 files), `continuousOn_partialDeriv_of_contDiffAt_one` (4
    files), `insertNth_mem_Icc` (4 files), `insertNth_mem_frontier_Icc_upper` / `_lower` (2 files),
    `hasDerivAt_insertNth_left` (3 files).
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/BoxGreen.lean:45–195`
  - `[main]` `lean/AnalysisBase/Sobolev/BoxReflection.lean:42–165` (file is 999 lines)
  - `[main]` `lean/AnalysisBase/Sobolev/BoxIntegrationByParts.lean:40–95`
  - `[main]` `lean/AnalysisBase/Sobolev/BoxPoincare.lean:40–95, 225–255`
  - `[main]` `lean/AnalysisBase/Sobolev/BoxTrace.lean:40–95`
- **Replacement:** Export the `ContDiffAt ℝ 1` coordinate-slice helpers and
  `box_integration_by_parts_aux` from `BoxIntegrationByParts.lean` (or `Domains/Box.lean`) and
  import across `BoxGreen`, `BoxReflection`, `BoxPoincare`, and `BoxTrace`.
- **Expected saving:** **~150 lines** (including ~85 lines in 999-line `BoxReflection.lean`).

### 1.10. Second-Order Local-Maximum Hessian Trace and Euclidean Matrix-CLM Bridge

- **Declarations:** `isLocalMax_deriv2_nonpos`, `hasDerivAt_add_smul`,
  `isLocalMax_fderiv_fderiv_nonpos`, `traceHessian`, `traceHessian_eq_sum`, `traceHessian_nonpos`,
  `matrixCLM`, `matrixCLM_apply`, `inner_matrixCLM`, `isSymmetric_matrixCLM`, `matrixCLM_single`,
  `traceHessian_matrixCLM`.
- **Files:**
  - `[main]` `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean:43–174, 478–525` (~145 lines; already
    on `0677451`).
  - `[work/PARABOLIC-WEAK-MAXIMUM-PRINCIPLE]` `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean:37–168`
    (132 lines).
- **Replacement:** Extract a shared helper module `lean/PDEBase/Common/HessianMaximum.lean`
  imported by both `PDEBase.Elliptic.WeakMaximumPrinciple` and
  `PDEBase.Parabolic.WeakMaximumPrinciple` (keeping the `PDEBase.Elliptic` and `PDEBase.Parabolic`
  namespaces distinct so `weak_maximum_principle` does not collide).
- **Expected saving:** **~115 lines**.

### 1.11. Torus Sobolev Bounded-Multiplier, `toW11`, Convolution-Norm, and Section Helpers

- **Declarations:**
  - `memLp_bounded_mul` (3 files), `tendsto_bounded_mul_fixed` (3 files × ~25L = 75L),
    `tendsto_bounded_mul` (2 files × ~32L = 64L)
  - `toW11`, `value_toW11`, `gradient_toW11` (3 files × ~22L = 66L)
  - `norm_smoothConvolution_le` (2 files × ~35L = 70L)
  - `quotient_section` (5 files: `Torus`, `TorusChainRule`, `TorusLattice`, `TorusLipschitz`,
    `TorusProducts`).
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/TorusChainRule.lean` (967 lines), `TorusLattice.lean`,
    `TorusProducts.lean`, `TorusLipschitz.lean`, `Torus.lean`, `Cylinder.lean`.
- **Replacement:** Place `quotient_section`, `toW11` (`W1p d p →L[ℝ] W1p d 1`),
  `norm_smoothConvolution_le`, and `tendsto_bounded_mul` in `Sobolev/Torus.lean` and
  `Sobolev/CylinderDensity.lean` (or `TorusDensity.lean`).
- **Expected saving:** **~165 lines**.

### 1.12. Partial Converse of Dominated Convergence (`L^p` Limit Has Dominated a.e. Subsequence)

- **Declarations:** `lp_limit_dominated_ae_subsequence` (`ConvergenceTheorems.lean:143–188`) +
  `exists_strictMono_le_half_pow` (`:122–139`) vs `exists_subseq_ae_tendsto_dominated`
  (`DominatedSubsequence.lean:42–77`). The two public theorems have **identical type signatures**.
- **Files:**
  - `[main]` `lean/AnalysisBase/Lp/DominatedSubsequence.lean:42–77` (36 lines; already on `0677451`).
  - `[work/LP-CONVERGENCE-THEOREMS]` `lean/AnalysisBase/Lp/ConvergenceTheorems.lean:120–189` (70
    lines).
- **Replacement:** Import `AnalysisBase.Lp.DominatedSubsequence` in `ConvergenceTheorems.lean` and
  define `theorem lp_limit_dominated_ae_subsequence := @exists_subseq_ae_tendsto_dominated` (1 line).
- **Expected saving:** **~65 lines**.

### 1.13. Functional-Analysis Hahn–Banach Submodule-Bound and Annihilator-Closure Helpers

- **Declarations:**
  - `apply_eq_zero_of_lt_on_submodule` (`Annihilators.lean:39–48`, `ClosedRange.lean:41–50`, plus
    inline copy in `Separability.lean:75–83`)
  - `opNorm_le_of_le_on_unit_ball` (`Annihilators.lean:52–70`, `ClosedRange.lean:54–72` — also
    replaceable by Mathlib, see §2.1)
  - `isClosed_orthogonalBilin[_topDualPairing]` and `isClosed_orthogonalBilin[_topDualPairing]_flip`
    (public in `Annihilators.lean:74–96`, re-proved privately in `ClosedRange.lean:75–95`)
  - `biorthogonal_eq_topologicalClosure` (public in `Annihilators.lean:121–150`, re-proved privately
    in `ClosedRange.lean:98–126` and `CompactOperators.lean`)
  - `ker_precomp_eq_orthogonalBilin_range` (`ClosedRange.lean` and `CompactOperators.lean`).
- **Files:**
  - `[work/FA-ANNIHILATORS]` `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:39–150`
  - `[work/FA-CLOSED-RANGE]` `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:41–155`
  - `[work/FA-COMPACT-OPERATORS]` `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:40–95`
  - `[work/FA-SEPARABILITY]` `lean/AnalysisBase/FunctionalAnalysis/Separability.lean:75–83`
- **Replacement:** Have `ClosedRange.lean` and `CompactOperators.lean` import `Annihilators.lean`
  once `FA-ANNIHILATORS` lands.
- **Expected saving:** **~95 lines** (excluding `opNorm_le_of_le_on_unit_ball` counted in §2.1).

### 1.14. Dual Separability of Finite Products and Null-Product-Test Lemma

- **Declarations:**
  - `separable_dual_pi`: `SeparableSpace (StrongDual ℝ (∀ i, E i))` (`[main]` `Sobolev/Torus.lean:245–260`
    and `[main]` `Sobolev/Cylinder.lean:505–520`, 16L × 2; already on `0677451`).
  - `ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero`: **public** in `[main]`
    `Sobolev/Cylinder.lean:469–492` (24L), re-proved privately in `[main]`
    `Sobolev/SobolevLines.lean:545–568` (24L).
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/Torus.lean:245–260`, `Cylinder.lean:469–520`,
    `SobolevLines.lean:545–568`.
- **Replacement:** Move `separable_dual_pi` to `FunctionalAnalysis/Separability.lean` (or
  `ReflexiveExtraction.lean`) and move `ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero` to a
  low-level `Lp` / `Domains` helper imported by both `Cylinder.lean` and `SobolevLines.lean`.
- **Expected saving:** **~40 lines** (including 24 lines from 1,056-line `SobolevLines.lean`).

### 1.15. Miscellaneous `Lp` and Inequality Duplications

- **Declarations & Files:**
  1. `memLp_tsum_of_tsum_eLpNorm_ne_top`: `[main]` `Domains/PeriodicConvolution.lean:254–273` (20L)
     and `[main]` `Lp/DominatedSubsequence.lean:24–38` (15L; docstring explicitly notes it was
     adapted from `PeriodicConvolution`).
  2. `norm_lpPairing_le`: `[main]` `Lp/Duality.lean:88–107` (20L) and `[main]`
     `Lp/DualityL1.lean:45–64` (20L).
  3. `young_epsilon`: `[main]` `Convex/GammaPower.lean:42–59` (18L) and
     `[work/GU-HAMILTONIAN-BOUNDS]` `MFG/Stationary/HamiltonianBounds.lean:38–55` (18L).
  4. `translateMap`, `shiftLp`, `shiftLp_zero`, `continuous_shiftLp`: `[main]`
     `Lp/KolmogorovRiesz.lean:160–210` (50L) and `[work/LP-MOLLIFICATION]`
     `Lp/Mollification.lean:168–232` (65L).
- **Replacement:** Export `memLp_tsum_of_tsum_eLpNorm_ne_top` from `Lp/DominatedSubsequence.lean`,
  `norm_lpPairing_le` from `Lp/Duality.lean`, `young_epsilon` from `Convex/GammaPower.lean`, and
  `continuous_shiftLp` from `Lp/Mollification.lean` (see also §4.2).
- **Expected saving:** **~100 lines**.

### 1.16. Paper Package Internal Duplication (`examples/FerreiraGomesUcer2025`)

- **Declarations:** `absorb_lower_power`, `lagrangian_lower`, `coercivity_integrand_lower`,
  `integrable_flux_dotProduct`, `memLp_densityCoefficient`, `integrable_operator_terms`,
  `integrable_operator_integrand`, `exists_operator_functional`,
  `operator_integrand_difference_nonneg`, `isMonotoneOperator_regularized`,
  `regularizedOperator_lower`, `isCoerciveOperator_regularized`.
- **Files:**
  - `[main]` `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/SimplePower/{Estimates,Operator,Regularized}.lean`
  - `[main]` `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Congestion/{Estimates,Operator,Regularized}.lean`
  - *(Note: `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean` vs `Spec/Definitions.lean`
    is **intentional** under the `AGENTS.md` standalone paper-challenge rule and must NOT be
    merged. Likewise `lean/Papers/FerreiraGomesUcer2025/PilotPort.lean` vs `PilotReprove.lean` on
    `0677451` has already been retired on live `main`.)*
- **Replacement:** Factor parameterized power-growth and regularized monotone-operator helpers into
  `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Common/` (or into `MFG` where
  reusable across papers).
- **Expected saving:** **~240 lines** inside `examples/FerreiraGomesUcer2025`.

---

## 2. Private Helpers That Duplicate Pinned Mathlib Declarations

Every Mathlib declaration below exists in `.lake/packages/mathlib` at both `074063781836` and
`56a005855ea1`.

### 2.1. Dual Operator-Norm Bound on the Unit Ball

- **Declarations:** `private lemma opNorm_le_of_le_on_unit_ball`
- **Files:**
  - `[work/FA-ANNIHILATORS]` `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:52–70` (19 lines)
  - `[work/FA-CLOSED-RANGE]` `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:54–72` (19 lines)
- **Replacement:** `ContinuousLinearMap.opNorm_le_of_unit_norm`
  (`Mathlib/Analysis/Normed/Operator/Basic.lean:305`) combined with `abs_le.mpr ⟨by linarith [hφ (-v) ...], hφ v hv.le⟩` (3 lines, in one shared place or inline).
- **Expected saving:** **~35 lines**.

### 2.2. Probability-Measure Power / `L^p` Monotonicity (Jensen on `[0, 1]`)

- **Declarations:**
  - `private theorem probability_jensen` (`BoxPoincare.lean`, `TorusPoincare.lean`)
  - `private theorem probability_rpow_lintegral_le` (`CylinderRellich.lean`)
  - `private lemma lintegral_rpow_le_of_probability` (`IntervalCharacterizations.lean`)
- **Files:**
  - `[main]` `lean/AnalysisBase/Sobolev/BoxPoincare.lean:267–279` (13 lines)
  - `[main]` `lean/AnalysisBase/Sobolev/TorusPoincare.lean:47–59` (13 lines; already on `0677451`)
  - `[main]` `lean/AnalysisBase/Sobolev/CylinderRellich.lean:63–71` (9 lines; already on `0677451`)
  - `[work/INTERVAL-SOBOLEV-CHARACTERIZATIONS]` `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:400–410` (11 lines)
- **Replacement:** `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`
  (`Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean:115`) for `[IsProbabilityMeasure μ]`,
  or `ENNReal.rpow_arith_mean_le_arith_mean_rpow` / `ConvexOn.map_integral_le`.
- **Expected saving:** **~40 lines**.

### 2.3. Equality on `[a, b]` of Continuous Functions Equal a.e. on `(a, b)`

- **Declarations:** `private lemma eqOn_Icc_of_continuousOn_of_ae_eq_Ioo`
- **Files:**
  - `[work/INTERVAL-SOBOLEV-EMBEDDING]` `lean/AnalysisBase/Sobolev/IntervalEmbedding.lean:195–201` (7 lines)
  - `[work/INTERVAL-SOBOLEV-CALCULUS]` `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:180–187` (8 lines)
  - `[work/INTERVAL-CHAIN-PRODUCTS]` `lean/AnalysisBase/Sobolev/IntervalChainProducts.lean:177–184` (8 lines)
- **Replacement:** `MeasureTheory.Measure.eqOn_Icc_of_ae_eq`
  (`Mathlib/MeasureTheory/Measure/OpenPos.lean:194`) together with
  `Measure.restrict_congr_set Ioo_ae_eq_Icc`.
- **Expected saving:** **~20 lines**.

### 2.4. Interval Integral on `a..b` ($a \le b$) vs Set Integral on `Ioo a b`

- **Declarations:** `private lemma intervalIntegral_eq_setIntegral_Ioo`
- **Files:**
  - `[work/INTERVAL-EXTENSION-DENSITY]` `lean/AnalysisBase/Sobolev/IntervalExtension.lean:41–44`
  - `[work/INTERVAL-SOBOLEV-EMBEDDING]` `lean/AnalysisBase/Sobolev/IntervalEmbedding.lean:32–35`
  - `[work/INTERVAL-SOBOLEV-CHARACTERIZATIONS]` `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:40–43`
  - `[work/INTERVAL-SOBOLEV-CALCULUS]` `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:40–43`
  - `[work/INTERVAL-DIRICHLET]` `lean/PDEBase/Elliptic/IntervalDirichlet.lean:41–44`
- **Replacement:** `intervalIntegral.integral_of_le h.le` followed by
  `MeasureTheory.integral_Ioc_eq_integral_Ioo` (`Mathlib/MeasureTheory/Integral/Bochner/Set.lean:705`).
- **Expected saving:** **~20 lines**.

### 2.5. Strictly Increasing Subsequence Extraction Along `Tendsto u atTop (𝓝 0)`

- **Declarations:** `private lemma exists_strictMono_le_half_pow`
- **Files:**
  - `[work/LP-CONVERGENCE-THEOREMS]` `lean/AnalysisBase/Lp/ConvergenceTheorems.lean:122–139` (18 lines)
- **Replacement:** `Filter.extraction_forall_of_eventually`
  (`Mathlib/Topology/Sequences.lean`, already used in 3 lines in
  `lean/AnalysisBase/Lp/DominatedSubsequence.lean:50–52`; also superseded as a whole by §1.12).
- **Expected saving:** **~15 lines** (counted in §1.12 if the whole theorem is aliased).

### 2.6. Vanishing of a Finite Regular Measure Tested Against Compactly Supported Functions

- **Declarations:** `private theorem measure_compact_eq_zero` + `private theorem measure_eq_zero_of_test`
- **Files:**
  - `[main]` `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean:155–232` (78 lines)
  - `[main]` `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean:120–197` (78 lines)
- **Replacement:** `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`
  (`Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean:408`, instantiated with `ν = 0`),
  reducing the step from $C_c^1(\Omega)$ to $C_c(\Omega)$ to a 10-line uniform smooth approximation
  via `Continuous.exists_contDiff_approx` (`Mathlib/Geometry/Manifold/SmoothApprox.lean:130`) or
  `ContDiffBump.convolution_tendsto_right_of_continuous`.
- **Expected saving:** **~130 lines** across both files (~55 lines beyond §1.3 deduplication).

### 2.7. `eLpNorm` at `p = 1` / Finite `p` vs Bochner Integral of Norm, and Unit `L¹` Norm of `ContDiffBump.normed`

- **Declarations:**
  - `eLpNorm_one_eq_ofReal_integral_abs` (`DunfordPettis.lean:147–153`, `BitingYoung.lean:145–151`)
  - `lintegral_rpow_enorm_eq_ofReal_norm_rpow` (`CylinderPoincare.lean:169–177`, `CylinderRellich.lean:167–175`)
  - `eLpNorm_normed_Bump_one` (`IntervalExtension.lean:871–879`, `IntervalCharacterizations.lean:508–516`)
- **Files:** `[main]` `DunfordPettis.lean`, `CylinderPoincare.lean`, `CylinderRellich.lean`;
  `[work/LP-BITING-YOUNG]` `BitingYoung.lean`; `[work/INTERVAL-*]` `IntervalExtension.lean`,
  `IntervalCharacterizations.lean`.
- **Replacement:** `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`
  (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:130`) +
  `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`
  (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:544`), `MemLp.eLpNorm_eq_integral_rpow_norm`
  (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`), and `ContDiffBump.integral_normed`
  (`Mathlib/Analysis/Calculus/BumpFunction/Normed.lean:68`).
- **Expected saving:** **~45 lines**.

### 2.8. Symmetry and Inner-Product Formula for `Matrix.toEuclideanCLM`

- **Declarations:** `isSymmetric_matrixCLM`, `inner_matrixCLM`
- **Files:**
  - `[main]` `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean:485–502` (18 lines)
  - `[work/PARABOLIC-WEAK-MAXIMUM-PRINCIPLE]` `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean:135–152` (18 lines)
- **Replacement:** `Matrix.isHermitian_iff_isSymmetric` and
  `Matrix.toEuclideanLin_conjTranspose_eq_adjoint`
  (`Mathlib/Analysis/InnerProductSpace/Adjoint.lean:1059`) together with
  `Matrix.coe_toEuclideanCLM_eq_toEuclideanLin` (`Mathlib/Analysis/CStarAlgebra/Matrix.lean:121`).
- **Expected saving:** **~25 lines**.

### 2.9. `EReal` Subtraction Cancellation `(a : EReal) - ((a : EReal) - b) = b`

- **Declarations:** `private theorem coe_sub_coe_sub_self`
- **Files:**
  - `[main]` `lean/AnalysisBase/Convex/Calculus.lean:70–83` (14 lines)
  - `[main]` `lean/AnalysisBase/Convex/FenchelRockafellar.lean:119–132` (14 lines)
- **Replacement:** `EReal.coe_sub` (`Mathlib/Data/EReal/Operations.lean:222`) + case-split on
  `b : EReal` via `cases b <;> simp [← EReal.coe_sub]` (3 lines).
- **Expected saving:** **~22 lines**.

### 2.10. Smooth Compactly Supported Cutoff Equal to `1` on `K` Inside Open `U`

- **Declarations:** `private theorem compact_cutoff`
- **Files:**
  - `[main]` `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean:137–153` (17 lines)
  - `[main]` `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean:102–118` (17 lines)
  - `[main]` `lean/AnalysisBase/BoundedVariation/BoxCompactness.lean:117–134` (18 lines)
  - `[main]` `lean/AnalysisBase/BoundedVariation/Coarea.lean:504–521` (18 lines)
- **Replacement:** Already calls `exists_contDiff_support_eq_eq_one_iff`
  (`Mathlib/Geometry/Manifold/PartitionOfUnity.lean:788`); combine with
  `exists_compact_between hK hU hKU` (`Mathlib/Topology/Separation/Regular.lean`) in a single 8-line
  public helper in `Domains/` or `BoundedVariation/VariationBasic.lean`.
- **Expected saving:** **~60 lines** (counted jointly with §1.6).

### 2.11. Compact Support from `tsupport ⊆ closedBall` and `HasDerivAt` Along a Line

- **Declarations:**
  - `hasCompactSupport_of_tsupport_subset_closedBall` (`[work/LP-MOLLIFICATION]` `Mollification.lean:80–85`, plus inline proofs in `SobolevInequalities.lean:415–432`, `IntervalExtension.lean`, `Coarea.lean`)
  - `hasDerivAt_add_smul` (`Elliptic/WeakMaximumPrinciple.lean:78–80`, `Parabolic/WeakMaximumPrinciple.lean:69–71`, `BoxCompactness.lean:275–288`)
- **Replacement:** `HasCompactSupport.of_support_subset_closedBall`
  (`Mathlib/Topology/Support.lean`) and inline `((hasDerivAt_id t).smul_const ξ).const_add x₀`.
- **Expected saving:** **~30 lines**.

### 2.12. `SeparableSpace` of Strong Duals and `Lp` Series Representative Transfer

- **Declarations:**
  - `separableSpace_of_strongDual_separableSpace` (`[work/FA-SEPARABILITY]` `Separability.lean:40–43` — already a 1-line wrapper around Mathlib's `separableSpace_of_separableSpace_strongDual`, noted so downstream callers in `Sobolev/` can call Mathlib directly where appropriate)
  - `memLp_tsum_of_tsum_eLpNorm_ne_top` (`Domains/PeriodicConvolution.lean:254–273` and `Lp/DominatedSubsequence.lean:24–38` — wraps `MeasureTheory.Lp.coeFn_tsum` in `Mathlib/MeasureTheory/Function/LpSpace/InfiniteSum.lean:146`).
- **Expected saving:** **~18 lines** (deduplicating the wrapper to one place).

---

## 3. Files Over 1,000 Lines (and 967–999-Line Watch List)

`AGENTS.md` sets a soft ceiling of **~1,000 lines per file**. At `REFACTOR-SCOUT` base (`0677451`)
no file exceeded 1,000 lines (largest: `Convex/Calculus.lean` at 1,003 lines on live `main`). On
live `main` (`8f922cbeff7b`) **7 files** exceed 1,000 lines, and across unlanded `work/*` branches
**6 more files** exceed 1,000 lines (**13 files total**).

### 3.1. Files Over 1,000 Lines on `main` (7 files)

1. **`[main]` `lean/AnalysisBase/BoundedVariation/SobolevInequalities.lean` — 1,992 lines**
   - *Current layout:*
     - `L33–386` (354L): Smooth gradient bound by variation and mollification contraction (`variation_normed_convolution_le`).
     - `L387–652` (266L): Cutoff approximation and global Gagliardo–Nirenberg–Sobolev inequality on `ℝ^d` (`bv_sobolev_inequality`, Theorem 5.10(i)).
     - `L653–1557` (905L): Radial shell reflection (`radReflect`) and smooth `L^{1*}` Sobolev–Poincaré inequality on balls (`unitBall_sobolev_le`, `ball_double_sobolev_le`).
     - `L1558–1992` (435L): BV Poincaré inequalities on balls (`bv_poincare_ball`, `bv_poincare_ball_zero_set`, Theorem 5.10(ii)–(iii)).
   - *Recommended split & dedup:* Remove duplicated divergence helpers (`L35–98`, §1.6, −35L) and split into three modules:
     - `SobolevGlobal.lean` (`L33–652`, **~610 lines**): mollification contraction + `bv_sobolev_inequality`.
     - `BallSobolevSmooth.lean` (`L653–1557`, **~905 lines**): radial reflection + smooth ball Sobolev–Poincaré.
     - `SobolevInequalities.lean` (`L1558–1992`, **~460 lines**, re-exporting `bv_sobolev_inequality` if needed): `bv_poincare_ball` and `bv_poincare_ball_zero_set`.

2. **`[main]` `lean/AnalysisBase/BoundedVariation/Coarea.lean` — 1,750 lines**
   - *Current layout:*
     - `L34–183` (150L): Private copies of divergence helpers and LSC (§1.6).
     - `L184–500` (317L): Superlevel perimeter measurability (`bv_levelSet_perimeter_measurable`) and layer-cake Fubini coarea converse (`bv_coarea_converse`, Theorem 5.9(ii)).
     - `L501–973` (473L): Private copies of cutoffs/exhaustions (`L501–632`, §1.6) + interior mollification variation bound (`variation_convolution_le`).
     - `L974–1750` (777L): Cubic `smoothStep` coarea upper bound (`L974–1303`), private `L¹` bump mollification (`L1306–1434`, §1.2), superlevel `L¹` identity, and `bv_coarea_formula` (Theorem 5.9(i)).
   - *Recommended split & dedup:* Deduplicate `L34–183`, `L501–632` (§1.6, −190L) and `L1306–1434` (§1.2, −115L), reducing total code from 1,750 to **~1,445 lines**, then split into:
     - `CoareaConverse.lean` (`L184–500`, **~345 lines**): `bv_levelSet_perimeter_measurable` and `bv_coarea_converse`.
     - `Coarea.lean` (`L633–1750` minus §1.2 copy, **~830 lines**): interior mollification bound, `smoothStep` upper bound, and `bv_coarea_formula`.

3. **`[main]` `lean/AnalysisBase/BoundedVariation/BoxCompactness.lean` — 1,504 lines**
   - *Current layout:*
     - `L36–203` (168L): Private copies of divergence/LSC/cutoff/exhaustion helpers (§1.6).
     - `L204–884` (681L): Interior coordinate-translation bound, `smoothSign`, vector translation estimate, and compact-cutoff `L¹` total boundedness (`totallyBounded_cutoff_mul`).
     - `L885–1083` (199L): Local BV compactness on open sets (`bv_local_compactness`).
     - `L1084–1504` (421L): Partial box reflection/shift step (`boxPartial`) and global BV compactness on open boxes (`bv_box_compactness`).
   - *Recommended split & dedup:* Deduplicate `L36–203` (§1.6, −110L) and split into:
     - `LocalCompactness.lean` (`L204–1083`, **~890 lines**): interior translation estimates + `bv_local_compactness`.
     - `BoxCompactness.lean` (`L1084–1504`, **~450 lines**): `bv_box_compactness` importing `LocalCompactness`.

4. **`[main]` `lean/AnalysisBase/Sobolev/CylinderRellich.lean` — 1,278 lines**
   - *Current layout:*
     - `L38–445` (408L): Spatial-slice weak derivatives (duplicating `CylinderPoincare` & `TorusRellich`, §1.7) + `eLpNorm_cylinder_space_translate_sub_le`.
     - `L446–724` (279L): Time smoothing kernel `timeSmooth` and `eLpNorm_timeSmooth_sub_le`.
     - `L725–1089` (365L): Space-time smoothing `spaceTimeSmooth` and finite `L^p` nets.
     - `L1090–1278` (189L): `cylinder_rellich_compact`, `cylinder_rellich_subsequence`, `cylinder_rellich_strong_weak_limit`.
   - *Recommended split & dedup:* Deduplicate `L40–326` and `L727–747` via `CylinderPoincare`, `TorusPoincare`, and `TorusRellich` (§1.7 + §2.2, **−245 lines**), bringing the file to **~1,033 lines**; extracting `timeSmooth` (`L446–724`) or `spaceTimeSmooth` (`L446–1089`) into `CylinderSmoothing.lean` (**~610 lines**) leaves `CylinderRellich.lean` at **~450 lines**.

5. **`[main]` `lean/AnalysisBase/Sobolev/SobolevLines.lean` — 1,056 lines**
   - *Deduplication only (no split needed):* Extracting the shared 1D FTC/test-primitive helpers (`L88–235`, §1.1, −115L) into `IntervalBase.lean` and importing `ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero` (`L545–568`, §1.14, −24L) drops `SobolevLines.lean` to **~917 lines**.

6. **`[main]` `lean/AnalysisBase/Sobolev/MorreyC1.lean` — 1,051 lines**
   - *Current layout:*
     - `L43–458` (416L): Segment FTC and Riesz potential ball-average estimate (`ball_average_potential_estimate_c1`).
     - `L459–843` (385L): Radial kernel integration and Morrey's inequality (`morrey_inequality_c1`).
     - `L844–1051` (208L): Riesz-kernel Young inequality and ball Poincaré inequality (`ball_poincare_c1`).
   - *Recommended split:* Extract `L43–458` (or `L844–1051`) into `RieszPotentialBall.lean` (**~450 lines**), leaving `MorreyC1.lean` at **~630 lines** (or keep potential + Morrey at **~840 lines** and move `ball_poincare_c1` to `BallPoincareC1.lean` at **~240 lines**).

7. **`[main]` `lean/AnalysisBase/Convex/Calculus.lean` — 1,003 lines** *(already 1,003 lines on `0677451`)*
   - *Deduplication only (no split needed):* Importing `conjugate_ne_bot`, `coe_sub_coe_sub_self`, `coe_sub_iInf`, `perturbation_integrand_eq`, `iSup_add_iSup_of_ne_bot`, and `subdifferential_zero_nonempty_of_bdd_ball` from `Conjugate.lean` / `FenchelRockafellar.lean` (§1.5, −294L) drops `Calculus.lean` to **~709 lines**.

### 3.2. Files Over 1,000 Lines on Unlanded Branches (6 files)

8. **`[work/INTERVAL-EXTENSION-DENSITY]` `lean/AnalysisBase/Sobolev/IntervalExtension.lean` — 1,172 lines**
   - *Deduplication only (or clean 2-way split):* Importing `IntervalBase.lean` (§1.1, −140L) and `Lp/Mollification.lean` + `line_convolution_weak_derivative` (§1.2, −230L) drops `IntervalExtension.lean` from 1,172 lines to **~800 lines** without even needing a module split (or optionally split Theorem 8.7 `interval_sobolev_density` into `IntervalDensity.lean`).

9. **`[work/LP-RIESZ-THORIN]` `lean/AnalysisBase/Lp/RieszThorin.lean` — 1,164 lines**
   - *Current layout:*
     - `L45–414` (370L): Real-pair complexification norm `cNorm` (`|a| + |b|` / polar integral representation) and `L¹` / `L^∞` complexified operator norm bounds (`integral_cNorm_T1_le`, `ae_cNorm_Tinfty_le`).
     - `L415–632` (218L): `SimpleFunc` indicator decomposition, `sfToLpLinear`, `lpInclusion`, and holomorphic power `signedCPow`.
     - `L633–1164` (532L): Hadamard three-lines bilinear simple-function bound (`abs_integral_T1_simpleFunc_le_unit`, 361L) and `riesz_thorin_interpolation`.
   - *Recommended refactor / split:* Shortening `L415–552` and `L656–710` via `SimpleFunc` / `LinearMap.mk₂` (§4.5, −95L) drops the file to ~1,069 lines; extracting `L45–414` (`cNorm` real-operator complexification bounds, reusable for complexification of real Banach/Lebesgue operators) into `Lp/RealComplexification.lean` (**~395 lines**) leaves `RieszThorin.lean` at **~695 lines**.

10. **`[work/BV-SECTIONAL-BRIDGE]` `lean/AnalysisBase/BoundedVariation/SectionalBridge.lean` — 1,125 lines**
    - *Deduplication + optional split:* Importing `IntervalBase.lean` for `interval_test_primitive` and `interval_ae_eq_const` (`L324–455`, §1.1, **−130 lines**) already drops `SectionalBridge.lean` to **~995 lines**. Splitting 1D cumulative-distribution IBP (`L34–564`, **~425 lines**, `IntervalCumulativeMeasure.lean`) from cylinder product-measure / sectional BV (`L565–1125`, **~575 lines**, `SectionalBridge.lean`) gives two clean 425–575-line files.

11. **`[work/INTERVAL-SOBOLEV-EMBEDDING]` `lean/AnalysisBase/Sobolev/IntervalEmbedding.lean` — 1,109 lines**
    - *Deduplication only:* Importing `IntervalBase.lean` (`L32–277`, §1.1 + §2.3 + §2.4, **−235 lines**) drops `IntervalEmbedding.lean` from 1,109 lines to **~874 lines**.

12. **`[work/INTERVAL-SOBOLEV-CHARACTERIZATIONS]` `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean` — 1,007 lines**
    - *Deduplication only:* Importing `Lp/Mollification.lean` and calling the file's own `line_convolution_weak_derivative` (`L498–751`, §1.2 + §2.2, **−240 lines**) drops `IntervalCharacterizations.lean` from 1,007 lines to **~767 lines**.

13. **`[work/LP-BITING-YOUNG]` `lean/AnalysisBase/Lp/BitingYoung.lean` — 1,001 lines**
    - *Deduplication only:* Importing `weak_subsequence_diagonal` and `exists_weak_subsequence_of_approximations` (`L35–151`, §1.8 + §2.7, **−115 lines**) drops `BitingYoung.lean` from 1,001 lines to **~886 lines**.

### 3.3. Near-Ceiling Watch List (967–999 Lines)

| Branch | File | Lines | Shrink path already identified |
|---|---|---:|---|
| `[main]` | `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean` | 999 | **−345L → ~654L** via §1.3 (`DerivativeInterface` Riesz lift) |
| `[main]` | `lean/AnalysisBase/Sobolev/BoxReflection.lean` | 999 | **−85L → ~914L** via §1.9 (`BoxIntegrationByParts` helpers) |
| `[main]` | `lean/AnalysisBase/Sobolev/BoxRellich.lean` | 999 | **−35L → ~964L** via §1.9 (`ContDiffAt ℝ 1` box helpers) |
| `[work/CYLINDER-LATTICE]` | `lean/AnalysisBase/Sobolev/CylinderLattice.lean` | 999 | Reuse cylinder slice helpers from `CylinderPoincare` / `TorusLattice` |
| `[work/LP-MAXIMAL-FUNCTION]` | `lean/AnalysisBase/Lp/MaximalFunction.lean` | 997 | Unify $(1,1)\text{–}(\infty,\infty)$ level split (`L711–882`, 172L) with `Marcinkiewicz.lean` |
| `[work/INTERVAL-DIRICHLET]` | `lean/PDEBase/Elliptic/IntervalDirichlet.lean` | 996 | **−83L → ~913L** via §1.1 (`IntervalBase.lean`) |
| `[work/LP-MARCINKIEWICZ]` | `lean/AnalysisBase/Lp/Marcinkiewicz.lean` | 996 | Share `eLpNormWeak` / `distribFun` with `MaximalFunction.lean` |
| `[main]` | `lean/AnalysisBase/Sobolev/CylinderDensity.lean` | 995 | Share `norm_smoothConvolution_le` (§1.11) |
| `[main]` | `lean/AnalysisBase/Sobolev/CylinderRepresentative.lean` | 972 | Stable; no growth expected |
| `[main]` | `lean/AnalysisBase/Sobolev/TorusChainRule.lean` | 967 | **−220L → ~747L** via §1.4 (`TorusModel` `C¹` IBP) + §1.11 |

---

## 4. Proofs Substantially Shortened by Current Mathlib Lemmas

Savings listed below exclude lines already counted in §§1–2.

### 4.1. Uniform Convergence of Mollifiers on Compact Sets via `BumpFunction/Convolution`

- **Declaration:** `convolution_uniform_convergence_on_compacts`
- **File:** `[work/LP-MOLLIFICATION]` `lean/AnalysisBase/Lp/Mollification.lean:107–232` (126 lines)
- **Replacement:** Mathlib's `MeasureTheory.convolution_tendsto_right`
  (`Mathlib/Analysis/Convolution.lean:834`, specialized to `ContDiffBump` in
  `Mathlib/Analysis/Calculus/BumpFunction/Convolution.lean:71, 83, 94`) proves uniform/filter
  convergence from uniform continuity on `K + closedBall 0 R` without re-deriving the integral
  splitting and norm estimate by hand.
- **Expected saving:** **~55 lines**.

### 4.2. `L^p` Mollifier Norm Contraction and Translation Continuity in `Mollification.lean`

- **Declarations:** `mollifier_tendsto_lp` (`h_norm_le` at `:270–336` + translation-continuity
  helper `exists_translation_eLpNorm_lt`)
- **File:** `[work/LP-MOLLIFICATION]` `lean/AnalysisBase/Lp/Mollification.lean:234–472` (239 lines,
  plus `exists_translation_eLpNorm_lt` earlier in the file)
- **Replacement:**
  1. Replace the 67-line manual `lintegral_Lp_lintegral_le` proof of `h_norm_le` (`:270–336`) by a
     10-line call to `AnalysisBase.Lp.young_convolution` (`lean/AnalysisBase/Lp/YoungConvolution.lean`,
     built on Mathlib's `MeasureTheory.Integrable.integrable_convolution` / Young infrastructure,
     already used in 10 lines in `IntervalExtension.lean:880–890`).
  2. Prove continuity of $y \mapsto \tau_y f \in L^p(\mathbb{R}^d)$ in **6 lines** via Mathlib's
     `Continuous.compMeasurePreservingLp` (`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean`,
     already used in 5 lines in `Coarea.lean:1318–1320`!), instead of a manual $C_c$ density
     $\varepsilon/3$ argument.
- **Expected saving:** **~105 lines**.

### 4.3. Density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$ via `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`

- **Declaration:** `smooth_compact_support_dense_lp`
- **File:** `[work/LP-MOLLIFICATION]` `lean/AnalysisBase/Lp/Mollification.lean:505–605` (101 lines)
- **Replacement:** Mathlib's `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`
  (`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean:142`) directly produces $g_0 \in C_c(\Omega)$
  with `eLpNorm (f - g_0) p (volume.restrict Ω) ≤ ε / 2`, eliminating the 45-line manual
  `hf.induction_dense` + `exists_eLpNorm_indicator_le` + `exists_isCompact_isClosed_sdiff_lt`
  induction; convolving the zero-extension of $g_0$ with `stdBump` finishes in ~35 lines.
- **Expected saving:** **~55 lines**.

### 4.4. Single-Variable Factoring of `iSup_add_iSup_of_ne_bot` on `EReal`

- **Declaration:** `private theorem iSup_add_iSup_of_ne_bot`
- **Files:** `[main]` `lean/AnalysisBase/Convex/FenchelRockafellar.lean:172–284` (113 lines; copy in
  `Convex/Calculus.lean:123–233` already counted in §1.5)
- **Replacement:** Prove the single-index lemma `EReal.add_iSup_of_ne_bot (hc : c ≠ ⊥) (hv : (⨆ j, v j) ≠ ⊥) : c + (⨆ j, v j) = ⨆ j, (c + v j)` in ~25 lines via `OrderIso` / `EReal.rec` (mirroring `ENNReal.add_iSup` in `Mathlib/Basic/ENNReal/Operations.lean:644`), then rewrite twice (`add_iSup_of_ne_bot`, `add_comm`, `iSup_comm`) instead of repeating the 55-line `lift S to ℝ` contradiction argument for both `u` and `v`.
- **Expected saving:** **~75 lines** in the canonical `FenchelRockafellar.lean` proof.

### 4.5. `SimpleFunc` Sum Representation and Bundled Bilinearity in `RieszThorin.lean`

- **Declarations:** `sfInd`, `simpleFunc_sum_apply`, `simpleFunc_eq_sum_nonzero_range`,
  `sum_nonzero_range_apply` (`:415–476`), plus manual `Finset.induction_on` bilinearity of `B` in
  `abs_integral_T1_simpleFunc_le_unit` (`:656–710`)
- **File:** `[work/LP-RIESZ-THORIN]` `lean/AnalysisBase/Lp/RieszThorin.lean:415–476, 656–710`
- **Replacement:** Use Mathlib's `MeasureTheory.SimpleFunc.coe_eq_sum` /
  `SimpleFunc.finset_sum_const_map_indicator` (`Mathlib/MeasureTheory/Function/SimpleFunc.lean`) and
  bundle `B : SimpleFunc α ℝ →ₗ[ℝ] SimpleFunc α ℝ →ₗ[ℝ] ℝ` via `LinearMap.mk₂ ℝ`, replacing both
  manual `Finset.induction_on` proofs with `map_sum` / `LinearMap.map_sum₂`. *(Note: the core complex
  interpolation step at `:940–960` already uses Mathlib's `Complex.norm_le_interp_of_mem_verticalClosedStrip₀₁'`
  from `Mathlib/Analysis/Complex/Hadamard.lean:483`.)*
- **Expected saving:** **~85 lines**.

### 4.6. Periodic Cell Coordinate-Fubini via `volume_preserving_piFinSuccAbove`

- **Declaration:** `integral_pi_partialDeriv_eq_zero` (187 lines)
- **File:** `[main]` `lean/AnalysisBase/Domains/TorusModel.lean:303–489` (canonical copy after §1.4
  generalizes it to `ContDiff ℝ 1`)
- **Replacement:** Replace the 187-line `MeasurableEquiv.piEquivPiSubtypeProd` coordinate-splitting
  plumbing with `MeasureTheory.volume_preserving_piFinSuccAbove` +
  `(Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Ioc` + `MeasureTheory.setIntegral_prod` (the same
  30-line pattern already used in `lean/AnalysisBase/Sobolev/BoxPoincare.lean:251–285` and
  `BoxGreen.lean:65–105`).
- **Expected saving:** **~95 lines**.

### 4.7. Closed-Range and Closed-Sum Theorems via `ContinuousLinearMap.isOpenMap`

- **Declarations:**
  - `isClosed_sup_of_isClosed_annihilator_sup` (`Annihilators.lean:480–657`, 178 lines)
  - `isClosed_range_of_isClosed_range_precomp` (`ClosedRange.lean:308–469`, 162 lines)
- **Files:**
  - `[work/FA-ANNIHILATORS]` `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:480–657`
  - `[work/FA-CLOSED-RANGE]` `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:308–469`
- **Replacement:** Apply Mathlib's Banach open-mapping theorem `ContinuousLinearMap.isOpenMap`
  (`Mathlib/Analysis/Normed/Operator/Banach.lean`) directly to the surjective continuous linear map
  onto the closed-range subspace `(E ⧸ A.ker) →L[ℝ] A.range` (via `Submodule.quotientEquivOfEqBot` /
  `ContinuousLinearEquiv.ofBijective`), avoiding manual dual unit-ball radius chasing.
- **Expected saving:** **~85 lines** across both files.

### 4.8. Dual of Convergent Sequences $c^*$ via Isomorphic Splitting $c \simeq c_0 \times \mathbb{R}$

- **Declaration:** `convergentSequences_strongDual_representation`
- **File:** `[work/FA-SEQUENCE-DUALS]` `lean/AnalysisBase/FunctionalAnalysis/SequenceDuals.lean:364–594` (231 lines)
- **Replacement:** Map $x \in c$ to $(x - (\lim x)\mathbf{1},\, \lim x) \in c_0 \times \mathbb{R}$ and
  use `lp.tsum_mul_le_mul_norm` / Mathlib's `lp` norm characterization (`Mathlib/Analysis/Normed/Lp/LpSpace.lean`)
  for the $c_0^* \cong \ell^1$ summability and norm equality, shortening the manual sign-perturbation
  truncation estimates.
- **Expected saving:** **~65 lines**.

### 4.9. Box $L^p$ Poincaré–Wirtinger Power Estimate via Coordinate Telescoping and Normalized Box Measure

- **Declaration:** `private theorem box_c1_poincare_wirtinger_power`
- **File:** `[main]` `lean/AnalysisBase/Sobolev/BoxPoincare.lean:501–772` (272 lines)
- **Replacement:** Equip `Icc a b` with the normalized probability measure `(volume (Icc a b))⁻¹ • volume.restrict (Icc a b)` (`MeasureTheory.isProbabilityMeasure_smul`) so `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` (`Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean:115`) replaces manual Hölder power-scaling along each coordinate slice, and telescope the $n$-step coordinate interpolation via `Finset.sum_range_sub`.
- **Expected saving:** **~65 lines**.
