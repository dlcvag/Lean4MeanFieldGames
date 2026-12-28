---
note: "FGU-Theorem-Weak-Growth"
lean_digest: "sha256:4cd24cdee4a7c79727250737c8bcaf62acc6c77c8c6ef729b42ab113a0ca8941"
---

<!-- generated:start -->
# Proof of Weak solutions under weak growth

The record of the Lean proof of [[FGU-Theorem-Weak-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`, in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit`

## Prerequisites

### Used in the statement

- [[FGU-Exponents]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[FGU-Unit-Cube]]
- [[FGU-Periodic-Function]]
- [[FGU-Regularity-H]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Smooth-Periodic-Test-Function]]
- [[FGU-Partial-Derivative]]
- [[Mathlib-Integral]]
- [[FGU-Weak-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Solution-Regularity]]
- [[FGU-Weak-Growth-Assumption]]
- [[FGU-Weak-Test-Pair]]
- [[Mathlib-Integrable]]
- [[FGU-Weak-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[FGU-Power-Growth-Assumption]]
- [[FGU-Simple-Flux]]
- [[Hemicontinuous-Operator]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Power-Map]]
- [[Lp-Duality-Map]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]
- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Boundary-Extensions]]
- [[Power-Growth-Coercivity-Bounds]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-Regularity-H1]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Torus-Sobolev-Space]]
- [[Power-Growth-Product-Space]]
- [[Power-Growth-MFG-Operator]]
- [[Torus-Gradient-Field]]
- [[Torus-Isotropic-Regularizer]]
- [[Power-Growth-Value-Regularizer]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Norm-Norm-Rpow-Smul]]
- [[Cube-Torus-AE-Predicates]]
- [[Cube-Torus-AE-Equality]]
- [[Torus-Sobolev-Graph-Norm]]
- [[Uniform-Estimates-Split-Constant]]
- [[Lp-Reflexive]]
- [[Reflexive-Product]]
- [[Torus-Sobolev-Reflexivity]]
- [[Cube-Torus-Lp-Membership]]
- [[Cube-Torus-Bochner-Integral]]
- [[Cube-Torus-Weak-Derivative-Equivalence]]
- [[Torus-Sobolev-Graph-Characterization]]
- [[Cube-To-Torus-Sobolev-Element]]
- [[Continuous-Norm-Rpow-Smul]]
- [[Convex-NonnegCone]]
- [[Cube-Torus-Extended-Lp-Norm]]
- [[Cube-Torus-Pointwise-Product]]
- [[Cube-Torus-Quotient-Round-Trip]]
- [[Eberlein-Smulian-Sequential]]
- [[Hemicontinuous-Operator-Restriction]]
- [[Hemicontinuous-Operator-Scalar-Multiple]]
- [[Hemicontinuous-Operator-Sum]]
- [[Inner-Norm-Rpow-Smul-Sub-Nonneg]]
- [[Integrable-Mfg-Segment-Majorant]]
- [[IsClosed-NonnegCone]]
- [[MemLp-Of-Mfg-Hamiltonian-Growth]]
- [[MemLp-Smul-Of-Mfg-Drift-Growth]]
- [[Monotone-Operator-Nonnegative-Multiple]]
- [[Monotone-Operator-Restriction]]
- [[Monotone-Operator-Sum]]
- [[Nemytskii-Continuous]]
- [[Strong-VI-Reflexive]]
- [[Weak-VI-Of-Strong-VI]]
- [[Weak-VI-On-TestSet-Of-Eventually-Eq]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (130): `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.single_le_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.single_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_abs`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_one`, `abs_zero`, `add_apply`, `add_div`, `add_le_add`, `add_le_add_right`, `add_lt_add`, `add_mul`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_add_right_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `conj_trivial`, `div_add'`, `div_eq_mul_inv`, `div_le_div_iff_of_pos_right`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one`, `div_le_self`, `div_lt_div_iff_of_pos_right`, `div_lt_self`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_one`, `inv_pos_of_pos`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_div_iff₀`, `le_div_self`, `le_inv_mul_iff₀`, `le_mul_of_one_le_left`, `le_mul_of_one_le_right`, `le_of_forall_pos_lt_add`, `lt_div_iff₀`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_assoc'`, `mul_div_cancel_left₀`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_div`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `nonneg_of_mul_nonneg_right`, `nsmul_eq_mul`, `one_div_mul_eq_div`, `one_div_pos`, `one_lt_mul_of_lt_of_le`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `smul_apply`, `smul_eq_mul`, `smul_neg`, `smul_sub`, `sq_abs`, `sub_add_cancel`, `sub_apply`, `sub_div`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `sum_apply`, `zero_add`, `zero_apply`, `zero_div`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_lt_one'`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (104): `Asymptotics.IsBigO.of_bound`, `Asymptotics.IsBigO.trans_isLittleO`, `Continuous.clm_apply`, `Continuous.norm`, `Continuous.rpow_const`, `ContinuousAt.rpow_const`, `Convex.linear_preimage`, `ConvexOn.add_strictConvexOn`, `ConvexOn.continuousOn`, `ConvexOn.le_slope_of_hasDerivAt`, `EuclideanSpace.inner_toLp_toLp`, `EuclideanSpace.norm_eq`, `Filter.Tendsto.rpow_const`, `Filter.Tendsto.rpow_const_nhds_zero`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasDerivWithinAt.congr_simp`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.hasLineDerivAt`, `HasFDerivAt.sub_const`, `HasLineDerivAt.tendsto_slope_zero_right`, `IsCompact.exists_bound_of_continuousOn`, `IsGreatest.pi_norm`, `Monotone.convexOn_univ_of_deriv`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `PiLp.norm_single`, `PiLp.proj_apply`, `Real.continuous_rpow_const`, `Real.hasDerivAt_rpow_const`, `Real.mul_rpow`, `Real.mul_self_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.one_le_rpow`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_add_le_add_rpow`, `Real.rpow_add_one`, `Real.rpow_add_one'`, `Real.rpow_inv_rpow`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_lt_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_rpow_inv`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.young_inequality_of_nonneg`, `Real.zero_rpow`, `StrictConvexOn.convexOn`, `StrictConvexOn.eq_of_isMinOn`, `WithLp.ofLp_sum`, `WithLp.toLp_injective`, `continuous_enorm`, `continuous_norm`, `convexOn_id`, `convex_Ici`, `convex_univ`, `dist_zero_right`, `enorm_zero`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope_left_right`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO`, `inner_sub_left`, `isBounded_iff_forall_norm_le`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_combo_lt_of_ne`, `norm_image_sub_le_of_norm_deriv_le_segment_01'`, `norm_le_pi_norm`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sum_le`, `norm_zero`, `pi_norm_le_iff_of_nonneg`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `squeeze_zero_norm'`, `strictConvexOn_rpow`, `tendsto_norm_cobounded_atTop`, `tendsto_norm_cocompact_atTop`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_rpow_atTop`, `toReal_enorm`
- Mathlib.Basic (18): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.one_lt_ofReal`, `ENNReal.one_lt_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.div_conj_eq_sub_one`, `Real.HolderConjugate.ennrealOfReal`, `Real.HolderConjugate.symm`, `Real.HolderTriple.lt`, `isEmpty_or_nonempty`
- Mathlib.Data (23): `Finset.mem_univ`, `Fintype.card_fin`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_image_of_mem`, `Set.mem_range_self`, `Set.mem_univ`, `Set.univ_inter`, `dotProduct_add`, `dotProduct_neg`, `dotProduct_smul`, `dotProduct_sub`, `dotProduct_zero`, `eq_intCast`, `eq_natCast`, `one_add_one_eq_two`, `smul_dotProduct`, `sub_dotProduct`, `zero_dotProduct`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Pi.basisFun_apply`, `slope_def_field`
- Mathlib.MeasureTheory (99): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.of_eval`, `AEMeasurable.prodMk`, `Continuous.measurable`, `ContinuousLinearMap.lpPairing_eq_integral`, `Measurable.add`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.fst`, `Measurable.iInf`, `Measurable.ite`, `Measurable.prodMk`, `Measurable.snd`, `Measurable.subtype_mk`, `MeasureTheory.AEEqFun.coeFn_zero_eq`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.neg`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.piecewise`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.div_const`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_const`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.eval`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.neg`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.of_eval`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.MemLp.piecewise`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.continuousOn_of_dominated`, `MeasureTheory.eLpNorm_congr_norm_ae`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_sum_le`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_div`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.lpNorm_nonneg`, `MeasureTheory.memLp_const`, `Real.conjExponent.eq_1`, `Real.volume_pi_Ico`, `aemeasurable_const`, `aemeasurable_id`, `aestronglyMeasurable_of_tendsto_ae`, `measurableSet_Ioi`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`, `nullMeasurableSet_lt`
- Mathlib.Order (66): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.filter_mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.Tendsto.atTop_div_const`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.Tendsto.mono_left`, `Filter.eventually_atTop`, `Filter.mem_inf_of_right`, `Filter.mem_principal_self`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.tendsto_atTop_add_const_right`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_atTop_mono'`, `Filter.tendsto_of_subseq_tendsto`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.mem_Ici`, `StrictMono.tendsto_atTop`, `StrictMonoOn.monotoneOn`, `ciInf_le`, `iInf_congr`, `inf_le_left`, `isMinOn_iff`, `le_antisymm`, `le_ciInf`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_choice`, `max_eq_left`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (98): `AntitoneOn.tendsto_nhdsGT`, `Bornology.IsBounded.bddAbove`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.dotProduct`, `Continuous.exists_forall_le`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.add`, `ContinuousAt.congr_of_eventuallyEq`, `ContinuousAt.const_mul`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eq_1`, `ContinuousAt.mul`, `ContinuousAt.smul`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.div_const`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `ContinuousWithinAt.continuousAt`, `DenseRange.exists_mem_open`, `DenseRange.piMap`, `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.add_const`, `Filter.Tendsto.const_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_const`, `Filter.Tendsto.fst_nhds`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.smul`, `Filter.Tendsto.snd_nhds`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Ioo_mem_nhdsGT`, `IsClosed.preimage`, `IsCompact.prod`, `IsOpen.continuousOn_iff`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `Metric.isBounded_closedBall`, `Metric.isBounded_range_of_tendsto`, `Rat.denseRange_cast`, `continuousOn_const`, `continuousOn_fst`, `continuousOn_snd`, `continuousOn_univ`, `continuous_add`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_iff_seqContinuous`, `continuous_mul_const`, `continuous_snd`, `continuous_sub_right`, `eventually_nhdsWithin_of_forall`, `ge_of_tendsto`, `gt_mem_nhds`, `isOpen_Iio`, `isOpen_lt`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `le_of_tendsto_of_tendsto'`, `lt_mem_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_iff_seq_tendsto`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_order`, `tendsto_subseq_of_bounded`

The proof also uses 795 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
