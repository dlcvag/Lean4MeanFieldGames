---
note: "Lipschitz-Domain-Trace-Top"
lean_digest: "sha256:1887a2fc1b3a43163b6e41ef2a6ebd8043e1ba0efc8df11be9758c2c009fc25d"
---

<!-- generated:start -->
# Proof of The trace theorem on Lipschitz domains at $p=\infty$

The record of the Lean proof of [[Lipschitz-Domain-Trace-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_isBoundaryTrace_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`
- `AnalysisBase.Sobolev.IsBoundaryTrace.unique_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Interval-C1-Endpoint-Bound]]
- [[Lipschitz-Domain-Morrey]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_singleton`, `Pi.add_apply`, `Pi.smul_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `add_comm`, `add_le_add`, `add_le_add_left`, `add_le_add_right`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `finsum_eq_sum_of_fintype`, `half_lt_self`, `half_pos`, `inv_one`, `inv_zero`, `le_self_add`, `mul_assoc`, `mul_comm`, `mul_le_mul_left`, `mul_le_mul_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pow`, `one_smul`, `smul_eq_mul`, `smul_zero`, `tsub_zero`, `vadd_eq_add`, `zero_add`, `zero_le`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (64): `AffineIsometryEquiv.apply_symm_apply`, `AffineIsometryEquiv.continuous`, `AffineIsometryEquiv.injective`, `AffineIsometryEquiv.map_vadd`, `AffineIsometryEquiv.symm_apply_apply`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.smul`, `Continuous.bounded_above_of_compact_support`, `Continuous.rpow_const`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_add_le_mul_rpow_add_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `HasCompactSupport.fderiv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `LinearIsometryEquiv.norm_map`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.sqrt_le_iff`, `Real.sqrt_one`, `WithLp.continuous_fst`, `WithLp.continuous_snd`, `WithLp.measurable_toLp`, `WithLp.ofLp_injective`, `WithLp.prod_continuous_toLp`, `WithLp.prod_dist_eq_of_L2`, `WithLp.prod_norm_eq_of_L2`, `contDiff_const`, `contDiff_id`, `enorm_add_le`, `enorm_mul`, `enorm_ne_top`, `enorm_one`, `enorm_smul`, `enorm_zero`, `fderiv_mul`, `fderiv_of_notMem_tsupport`, `finrank_euclideanSpace_fin`, `hasDerivAt_id`, `norm_nonneg`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (18): `ENNReal.add_lt_top`, `ENNReal.add_ne_top`, `ENNReal.coe_ne_top`, `ENNReal.div_lt_top`, `ENNReal.div_top`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.natCast_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.one_ne_top`, `ENNReal.smul_def`, `ENNReal.sum_ne_top`, `NNReal.coe_nonneg`
- Mathlib.Data (15): `Finset.univ_unique`, `Function.Injective.preimage_image`, `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_inter`, `Set.image_mono`, `Set.image_preimage_eq_inter_range`, `Set.inter_subset_left`, `Set.mem_iUnion₂`, `Set.mem_preimage`, `Set.mem_sdiff`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.comp`
- Mathlib.Geometry (4): `ContMDiffMap.contMDiff`, `SmoothPartitionOfUnity.exists_isSubordinate`, `SmoothPartitionOfUnity.sum_eq_one`, `contMDiff_iff_contDiff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (63): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousOn.integrableOn_compact`, `Homeomorph.measurableEmbedding`, `IsClosed.measurableSet`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `IsometryEquiv.measurePreserving_hausdorffMeasure`, `LinearIsometryEquiv.measurePreserving`, `LipschitzWith.hausdorffMeasure_image_le`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.indicator`, `Measurable.pow_const`, `MeasurableSet.preimage`, `MeasureTheory.Ioc_ae_eq_Icc`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_le_of_ae_bound`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`, `MeasureTheory.Measure.isAddLeftInvariant_eq_smul`, `MeasureTheory.Measure.le_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.lintegral_comp`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.MemLp.toLp_congr`, `MeasureTheory.MemLp.toLp_const_smul`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finset_sum`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_map`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.setLIntegral_congr`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.setLIntegral_one`, `WithLp.volume_preserving_toLp`, `measurableSet_Icc`, `measurableSet_Ioc`
- Mathlib.Order (23): `Eq.ge`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Ne.lt_top`, `Set.mem_iUnion`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `not_lt`
- Mathlib.Topology (51): `Bornology.IsBounded.closure`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.const_smul`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `ContinuousOn.prodMk`, `Homeomorph.image_frontier`, `Homeomorph.isOpenMap`, `IsCompact.elim_finite_subcover`, `IsOpen.frontier_eq`, `IsOpen.inter`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.isBounded_ball`, `Metric.isClosed_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `Real.dist_eq`, `TopologicalSpace.Opens.isOpen`, `closure_lt_subset_le`, `continuousOn_iff'`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_nonneg`, `frontier_inter_open_inter`, `frontier_subset_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isClosed_eq`, `isClosed_frontier`, `isClosed_tsupport`, `isOpen_lt`, `mem_closure_iff`, `mem_closure_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `subset_closure`, `subset_tsupport`, `tsupport_mul_subset_left`
- TauCeti.Analysis (2): `TauCeti.W1p.value_add_ae`, `TauCeti.W1p.value_smul_ae`

The proof also uses 569 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
