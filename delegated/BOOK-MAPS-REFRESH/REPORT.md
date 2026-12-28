# BOOK-MAPS-REFRESH Report

Refreshed the three textbook maps and `docs/BOOK_COVERAGE.md` against `HEAD` (`f925b0f`) of `work/BOOK-MAPS-REFRESH`. No Lean files were written or modified.

## 1. State counts before and after

### `paper_registry/inventory/Brezis2011-map.csv` (250 rows)

| State | Before | After | Delta |
|---|---:|---:|---:|
| `on-main` | 44 | 124 | +80 |
| `unlanded` | 79 | 0 | -79 |
| `mathlib` | 50 | 50 | +0 |
| `mathlib-partial` | 9 | 8 | -1 |
| `missing` | 68 | 68 | +0 |
| **Total** | **250** | **250** | **0** |

### `paper_registry/inventory/EvansGariepy2015-map.csv` (150 rows)

| State | Before | After | Delta |
|---|---:|---:|---:|
| `on-main` | 17 | 39 | +22 |
| `unlanded` | 6 | 3 | -3 |
| `mathlib` | 35 | 35 | +0 |
| `mathlib-partial` | 30 | 14 | -16 |
| `missing` | 62 | 59 | -3 |
| **Total** | **150** | **150** | **0** |

### `paper_registry/inventory/EkelandTemam1999-classified.csv` (161 rows)

| Status | Before | After | Delta |
|---|---:|---:|---:|
| `project` | 40 | 51 | +11 |
| `mathlib` | 4 | 4 | +0 |
| `partly-mathlib` | 9 | 6 | -3 |
| `sibling` | 3 | 2 | -1 |
| `missing` | 105 | 98 | -7 |
| **Total** | **161** | **161** | **0** |

In addition to the 11 status changes in `EkelandTemam1999-classified.csv`, all **32** existing `project` rows (and 1 `sibling` row, `Proposition I.5.5`) that carried `(work/…)` tags were verified on `main`, had their `(work/…)` tags removed, and received exact `lean/...:line` locations in `where` (`Proposition II.3.2` was also updated with `browder_minty_surjective` and `strictly_monotone_injective`).

## 2. Verification `grep` commands

Every library declaration name written or updated in the three CSVs was verified against `lean/` in this clone:

```bash
# Verify any individual declaration short name and namespace in lean/:
grep -rn -E '^\s*(protected\s+)?(noncomputable\s+)?(theorem|lemma|def|abbrev|structure|class)\s+<short_name>\b' lean/

# Batch-verify every library file:line reference across all three CSVs:
grep -rn -oE 'lean/[A-Za-z0-9_/.-]+\.lean:[0-9]+' \
  paper_registry/inventory/Brezis2011-map.csv \
  paper_registry/inventory/EvansGariepy2015-map.csv \
  paper_registry/inventory/EkelandTemam1999-classified.csv

# CSV structural integrity and row-count check:
python3 -c "import csv; print(len(list(csv.DictReader(open('paper_registry/inventory/Brezis2011-map.csv')))))"
python3 -c "import csv; print(len(list(csv.DictReader(open('paper_registry/inventory/EvansGariepy2015-map.csv')))))"
python3 -c "import csv; print(len(list(csv.DictReader(open('paper_registry/inventory/EkelandTemam1999-classified.csv')))))"
```

## 3. `unlanded` rows whose declarations were not found in `lean/`

- **`Brezis2011-map.csv`:** None (all 79 `unlanded` rows were found on `main` and moved to `on-main`).
- **`EkelandTemam1999-classified.csv`:** None of the 32 `project` rows with `(work/…)` tags were missing (all 32 were found on `main`).
- **`EvansGariepy2015-map.csv`:** **3 rows** (all from packet `LP-LUSIN`, absent from `lean/` on `HEAD` and left as `unlanded`):
  1. Row 15 — `Theorem 1.14` (p. 21, *Lusin's Theorem*): `AnalysisBase.Lp.lusin_theorem` (packet `LP-LUSIN`).
  2. Row 16 — `Theorem 1.15` (p. 22, *Approximation by continuous functions*): `AnalysisBase.Lp.lusin_continuous_approximation` (packet `LP-LUSIN`).
  3. Row 21 — `Theorem 1.20` (p. 28, *Variant of Dominated Convergence Theorem*): `AnalysisBase.Lp.dominated_convergence_variable_dominators` (packet `LP-LUSIN`).

## 4. Rows whose state changed

### 4.1 `Brezis2011-map.csv` (80 rows)

| Row | Label | Old state | New state | Declaration(s) |
|---:|---|---|---|---|
| 8 | `Corollary 1.8` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot; AnalysisBase.FunctionalAnalysis.dense_subspace_iff_forall_dual_eq_zero` |
| 9 | `Proposition 1.9` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure` |
| 16 | `Corollary 2.3` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise` |
| 17 | `Corollary 2.4` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual` |
| 18 | `Corollary 2.5` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual` |
| 21 | `Corollary 2.8` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent` |
| 23 | `Theorem 2.10` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add` |
| 24 | `Corollary 2.11` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate` |
| 25 | `Theorem 2.12` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff` |
| 27 | `Proposition 2.14` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection` |
| 28 | `Corollary 2.15` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection` |
| 29 | `Theorem 2.16` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed` |
| 31 | `Corollary 2.18` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.ker_precomp_eq_orthogonalBilin_range; AnalysisBase.FunctionalAnalysis.orthogonalBilin_ker_precomp_eq_topologicalClosure_range; AnalysisBase.FunctionalAnalysis.range_precomp_le_orthogonalBilin_ker` |
| 32 | `Theorem 2.19` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.closed_range_theorem` |
| 33 | `Theorem 2.20` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below` |
| 34 | `Theorem 2.21` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below` |
| 35 | `Lemma 3.1` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.weakSpace_isTopologicalBasis` |
| 40 | `Proposition 3.6` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm` |
| 44 | `Theorem 3.10` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear` |
| 49 | `Corollary 3.15` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.weakStar_ker_isClosed_iff; AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff` |
| 51 | `Theorem 3.17` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball` |
| 55 | `Corollary 3.21` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive` |
| 56 | `Corollary 3.22` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact` |
| 57 | `Corollary 3.23` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists` |
| 61 | `Corollary 3.27` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.reflexive_and_separableSpace_iff_strongDual` |
| 62 | `Theorem 3.28` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace` |
| 63 | `Theorem 3.29` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual` |
| 67 | `Theorem 3.33` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian` |
| 68 | `Theorem 4.1` | `unlanded` | `on-main` | `AnalysisBase.Lp.beppo_levi_monotone_convergence` |
| 69 | `Theorem 4.2` | `unlanded` | `on-main` | `AnalysisBase.Lp.lebesgue_dominated_convergence` |
| 83 | `Proposition 4.16` | `unlanded` | `on-main` | `AnalysisBase.Lp.integral_convolution_mul` |
| 84 | `Proposition 4.17` | `unlanded` | `on-main` | `AnalysisBase.Lp.essential_support` |
| 85 | `Proposition 4.18` | `unlanded` | `on-main` | `AnalysisBase.Lp.essential_support_convolution_subset` |
| 88 | `Proposition 4.21` | `unlanded` | `on-main` | `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts` |
| 89 | `Theorem 4.22` | `unlanded` | `on-main` | `AnalysisBase.Lp.mollifier_tendsto_lp` |
| 90 | `Corollary 4.23` | `unlanded` | `on-main` | `AnalysisBase.Lp.smooth_compact_support_dense_lp` |
| 93 | `Theorem 4.26` | `unlanded` | `on-main` | `AnalysisBase.Lp.kolmogorov_riesz_local` |
| 95 | `Corollary 4.28` | `unlanded` | `on-main` | `AnalysisBase.Lp.convolution_compactness` |
| 99 | `Theorem 4.32` | `unlanded` | `on-main` | `AnalysisBase.Lp.riesz_thorin_interpolation` |
| 101 | `Proposition 5.1` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive` |
| 103 | `Proposition 5.3` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive` |
| 108 | `Corollary 5.8` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer` |
| 121 | `Theorem 6.4` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint` |
| 123 | `Theorem 6.6` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.fredholm_alternative` |
| 125 | `Theorem 6.8` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum` |
| 126 | `Proposition 6.9` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds` |
| 128 | `Theorem 6.11` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors` |
| 129 | `Theorem 6.12` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator` |
| 142 | `Theorem 8.2` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_continuous_representative` |
| 143 | `Proposition 8.3` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_duality_characterization` |
| 144 | `Proposition 8.4` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_w1_infty_iff_lipschitz` |
| 145 | `Proposition 8.5` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.line_sobolev_translation_characterization` |
| 146 | `Theorem 8.6` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_extension; AnalysisBase.Sobolev.interval_sobolev_extension_reflection` |
| 147 | `Theorem 8.7` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_density` |
| 148 | `Theorem 8.8` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_sup_bound; AnalysisBase.Sobolev.interval_sobolev_compact_embedding` |
| 149 | `Corollary 8.9` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.half_line_sobolev_decay` |
| 150 | `Corollary 8.10` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_product_rule` |
| 151 | `Corollary 8.11` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_chain_rule` |
| 152 | `Theorem 8.12` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_zero_boundary` |
| 153 | `Proposition 8.13` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.interval_sobolev_poincare` |
| 155 | `Proposition 8.15` | `unlanded` | `on-main` | `PDEBase.Elliptic.interval_dirichlet_weak_solution` |
| 156 | `Proposition 8.16` | `unlanded` | `on-main` | `PDEBase.Elliptic.interval_dirichlet_classical_regularity` |
| 159 | `Theorem 8.19` | `unlanded` | `on-main` | `PDEBase.Elliptic.interval_dirichlet_maximum_principle` |
| 160 | `Corollary 8.20` | `unlanded` | `on-main` | `PDEBase.Elliptic.interval_dirichlet_comparison` |
| 216 | `Proposition 11.3` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff` |
| 217 | `Proposition 11.4` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented` |
| 219 | `Proposition 11.6` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented` |
| 220 | `Proposition 11.7` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion` |
| 222 | `Proposition 11.9` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry` |
| 223 | `Proposition 11.10` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry` |
| 224 | `Proposition 11.11` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.reflexive_quotient` |
| 225 | `Proposition 11.12` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient` |
| 226 | `Proposition 11.13` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.annihilator_finiteDimensional_and_finrank_eq` |
| 227 | `Proposition 11.14` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.preannihilator_finiteDimensional_and_finrank_eq` |
| 229 | `Proposition 11.16` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.separableSpace_lp_and_c0_and_c` |
| 230 | `Proposition 11.17` | `unlanded` | `on-main` | `AnalysisBase.Lp.not_separableSpace_lp_infty` |
| 232 | `Proposition 11.19` | `unlanded` | `on-main` | `AnalysisBase.Lp.c0_dual_is_l1` |
| 233 | `Proposition 11.20` | `unlanded` | `on-main` | `AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation` |
| 234 | `Proposition 11.21` | `unlanded` | `on-main` | `AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive` |
| 247 | `Proposition 11.34` | `mathlib-partial` | `on-main` | `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors_of_adjoint_eq; AnalysisBase.FunctionalAnalysis.exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_adjoint_eq` |

### 4.2 `EvansGariepy2015-map.csv` (22 rows)

| Row | Label | Old state | New state | Declaration(s) |
|---:|---|---|---|---|
| 1 | `Theorem 1.1` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.isCaratheodory_restrict; MeasureTheory.measure_empty; MeasureTheory.measure_mono; MeasureTheory.measure_iUnion_le` |
| 5 | `Theorem 1.5` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.measure_ext_of_closedRectangles; AnalysisBase.Lp.measure_ext_of_closedRectangles_euclideanSpace` |
| 13 | `Theorem 1.12` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator` |
| 26 | `Theorem 1.25` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.exists_countable_disjoint_subfamily_variant` |
| 30 | `Lemma 1.2` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.measure_le_mul_of_liminf_le; AnalysisBase.Lp.mul_measure_le_of_le_limsup` |
| 34 | `Theorem 1.32` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.ae_tendsto_average_closedBall` |
| 35 | `Theorem 1.33` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow` |
| 36 | `Theorem 1.34` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow_closedBall_mem` |
| 38 | `Theorem 1.36` | `missing` | `on-main` | `AnalysisBase.Lp.HasApproxLimit.unique; AnalysisBase.Lp.HasApproxLimit` |
| 41 | `Theorem 1.39` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.exists_measure_of_nonneg_testFunctional` |
| 46 | `Theorem 1.44` | `unlanded` | `on-main` | `AnalysisBase.Lp.biting_lemma` |
| 48 | `Theorem 1.46` | `unlanded` | `on-main` | `AnalysisBase.Lp.young_measure_existence` |
| 50 | `Theorem 2.2` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.hausdorffMeasure_zero_eq_count; AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_lt; MeasureTheory.hausdorffMeasure_real; MeasureTheory.hausdorffMeasure_smul₀; Isometry.hausdorffMeasure_image` |
| 51 | `Lemma 2.1` | `missing` | `on-main` | `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero` |
| 53 | `Lemma 2.3` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.nullMeasurableSet_regionUnderGraph` |
| 60 | `Theorem 2.9` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.le_dimH_graph; AnalysisBase.Lp.dimH_graph_eq_of_lipschitzWith` |
| 62 | `Theorem 3.1` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.exists_lipschitzWith_extension; AnalysisBase.Lp.exists_lipschitzWith_extension_euclideanSpace` |
| 66 | `Theorem 3.5` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.exists_polar_decomposition_of_finrank_le; AnalysisBase.Lp.exists_polar_decomposition_of_finrank_ge` |
| 67 | `Theorem 3.6` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.abs_det_sq_eq_det_adjoint_comp; AnalysisBase.Lp.abs_det_sq_eq_det_comp_adjoint; AnalysisBase.Lp.exists_polar_decomposition_abs_det_sq_of_finrank_le; AnalysisBase.Lp.exists_polar_decomposition_abs_det_sq_of_finrank_ge; AnalysisBase.Lp.abs_det_adjoint_eq_abs_det; LinearMap.normDet_sq` |
| 68 | `Theorem 3.7` | `mathlib-partial` | `on-main` | `AnalysisBase.Lp.det_transpose_mul_self_eq_sum_sq; AnalysisBase.Lp.abs_det_sq_eq_sum_sq_of_polar_le` |
| 86 | `Theorem 4.5` | `unlanded` | `on-main` | `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient` |
| 115 | `Theorem 5.11` | `missing` | `on-main` | `AnalysisBase.BoundedVariation.isoperimetric_inequality; AnalysisBase.BoundedVariation.relative_isoperimetric_inequality` |

### 4.3 `EkelandTemam1999-classified.csv` (11 rows)

| Row | Label | Old state | New state | Declaration(s) |
|---:|---|---|---|---|
| 11 | `Proposition I.2.4` | `missing` | `project` | `AnalysisBase.Convex.eq_bot_or_eq_top_of_lsc_convex (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:187)` |
| 21 | `Corollary I.4.1` | `missing` | `project` | `AnalysisBase.Convex.conjugate_biconjugate_eq (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:67)` |
| 24 | `Corollary I.5.1` | `missing` | `project` | `AnalysisBase.Convex.convex_subdifferential (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:85); AnalysisBase.Convex.isClosed_weakDual_subdifferential (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:144); AnalysisBase.Convex.isClosed_subdifferential (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:152)` |
| 33 | `Theorem I.6.1` | `missing` | `project` | `AnalysisBase.Convex.ekeland_variational_principle (lean/AnalysisBase/Convex/Ekeland.lean:186); AnalysisBase.Convex.ekeland_variational_principle_real (lean/AnalysisBase/Convex/Ekeland.lean:138, unit-scale complete-metric form; scaled radius follows by rescaling the metric)` |
| 35 | `Theorem I.6.2` | `missing` | `project` | `AnalysisBase.Convex.brondsted_rockafellar (lean/AnalysisBase/Convex/BrondstedRockafellar.lean:142)` |
| 36 | `Corollary I.6.2` | `missing` | `project` | `AnalysisBase.Convex.subdifferentiable_dense (lean/AnalysisBase/Convex/BrondstedRockafellar.lean:264)` |
| 37 | `Proposition II.1.1` | `partly-mathlib` | `project` | `AnalysisBase.Convex.isClosed_convex_minimizers (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:258); AnalysisBase.Convex.minimizer_unique_of_strictConvexOn (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:337)` |
| 38 | `Proposition II.1.2` | `sibling` | `project` | `AnalysisBase.Convex.exists_minimizer_of_reflexive (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:288); AnalysisBase.Convex.minimizer_unique_of_strictConvexOn (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:337)` |
| 39 | `Proposition II.2.1` | `partly-mathlib` | `project` | `AnalysisBase.Convex.isMinOn_iff_variational_inequality (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:454); AnalysisBase.Convex.variational_inequality_iff_minty (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:472)` |
| 40 | `Proposition II.2.2` | `missing` | `project` | `AnalysisBase.Convex.isMinOn_add_iff_mixed_variational_inequality (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:507); AnalysisBase.Convex.mixed_variational_inequality_iff_minty (lean/AnalysisBase/Convex/EkelandTemamBasics.lean:565)` |
| 124 | `Proposition VI.1.2` | `partly-mathlib` | `project` | `AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal (lean/AnalysisBase/Convex/Minimax.lean:39); isSaddlePointOn_value` |

## 5. Records that look wrong or partial and were left alone

1. **`EkelandTemam1999-classified.csv`, Row 73 (`Proposition IV.1.1`, p. 77, Krasnosel'skii's theorem):** Pre-existing `status = project` row (without a `work/…` remark) whose `where` column names `AnalysisBase.Lp.Nemytskii.continuous_nemytskii; AnalysisBase.Lp.Nemytskii.memLp_comp_of_caratheodory`. Neither name exists in `lean/`; the actual declarations in `lean/AnalysisBase/Lp/Nemytskii.lean` are `AnalysisBase.Lp.memLp_nemytskii` (`:77`) and `AnalysisBase.Lp.tendsto_nemytskii` (`:163`). Moreover, `tendsto_nemytskii` assumes an explicit polynomial growth bound `|H x v| <= a x + C * ||v|| ^ (r / s)` and scalar target `R`, whereas Ekeland–Témam's Proposition IV.1.1 assumes only that the Carathéodory superposition operator maps `L^p(Omega; E)` into `L^r(Omega; F)` for Banach spaces `E, F`. Left untouched per task rules (it is neither an `unlanded` / `work/…` row nor a `missing` / `partly-mathlib` / `sibling` row).
2. **`EkelandTemam1999-classified.csv`, Row 2 (`Corollary I.1.2`, p. 5):** Has `status = mathlib`, with `where = geometric_hahn_banach_closed_compact; AnalysisBase.Convex.quantitative_strict_separation (work/CONVEX-INTERFACES)`. Although `AnalysisBase.Convex.quantitative_strict_separation` is on `main` at `lean/AnalysisBase/Convex/Interfaces.lean:82`, Rule 3 forbids modifying `mathlib` rows, so this row was left completely untouched.
3. **`EkelandTemam1999-classified.csv`, `name` embellishments on `Proposition I.2.4` (Row 11) and `Corollary I.6.2` (Row 36):** Checked against the scanned pages of `EkelandTemam1999.pdf` (pp. 11 and 32–33). Proposition I.2.4 in the book states only *"If F : V -> R-bar is a l.s.c. convex function and assumes the value -infinity, it cannot take any finite value"* (no boundary-continuity clause), and Corollary I.6.2 states only *"The set of points where F is subdifferentiable is dense in dom F"* (no dual effective-domain clause). Both book statements are proved in full on `main`, while the `name` column was left unchanged per Rule 4.
4. **Partial or restricted library theorems kept at `mathlib-partial` / `partly-mathlib` / `missing` after statement comparison:**
   - `EvansGariepy2015-map.csv`, Row 142 (`Theorem 6.7`, p. 267): `exists_const_abs_le_average_of_convexOn` (`lean/AnalysisBase/Convex/ConvexLocalBounds.lean:147`) proves the `L^infty`-by-`L^1` half of part (ii), while the `ess sup |Df|` gradient bound in (ii) and `D^2 f >= 0` in (iii) are not on `main`; kept `mathlib-partial` with updated `declaration`, `evidence`, and `remark`.
   - `Brezis2011-map.csv`, Row 205 (`Theorem 10.6`, p. 334): `PDEBase.Parabolic.weak_maximum_principle` (`lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean:388`) requires `C^1_t C^2_x` regularity up to `t = T` on `U x (0, T]`, whereas Brezis Theorem 10.6 assumes regularity only on the open cylinder `Omega x (0, T)`; kept `missing` and noted in `remark`.
   - `EkelandTemam1999-classified.csv`, Row 34 (`Corollary I.6.1`, p. 30), Row 130 (`Proposition VI.2.1`, p. 171), and Row 132 (`Proposition VI.2.3`, p. 175): `almost_critical_minimizing_sequence` (`Ekeland.lean:322`) omits the `||u - v|| <= sqrt(epsilon)` localization near a given `u`; `von_neumann_minimax` (`Minimax.lean:59`) and `sion_minimax` (`Minimax.lean:85`) assume topological compactness (`IsCompact`) rather than reflexive-Banach boundedness/coercivity; kept at `missing`, `partly-mathlib`, and `missing` respectively, with exact `where` annotations.
5. **`Brezis2011-map.csv`, Row 2 (`Theorem 1.2`, p. 2):** Pre-existing `mathlib` row retaining an inventory extraction error (in the book this is `Corollary 1.2` on p. 3, already noted in its `remark`); left untouched per Rules 3 and 4.
6. **`Brezis2011-map.csv`, Row 165 (`Proposition 9.3`):** Pre-existing `evidence` / `remark` cite `lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean:569`, which is the docstring line immediately preceding `exists_Lp_of_differenceQuotient_bound` (`:572`); left as a pre-existing analogue note on a `missing` row.
