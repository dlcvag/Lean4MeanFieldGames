---
note: "FGU-Theorem-Congestion-Growth"
lean_digest: "sha256:a12b468c65051122466818c8ad2965bca4d3814a8fbb6fe81bc3c85e80cf76c2"
---

<!-- generated:start -->
# Proof of Strong solutions under congestion growth

The record of the Lean proof of [[FGU-Theorem-Congestion-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`, in `Papers.FerreiraGomesUcer2025.Congestion.Main`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[FGU-Unit-Cube]]
- [[FGU-Limiting-Flux]]
- [[FGU-Congestion-Growth-Assumption]]
- [[FGU-Exponents]]
- [[FGU-Extended-Hamiltonian]]
- [[FGU-Periodic-Function]]
- [[FGU-Regularity-H]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Smooth-Periodic-Test-Function]]
- [[FGU-Partial-Derivative]]
- [[Mathlib-Integral]]
- [[FGU-Weak-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Solution-Regularity]]
- [[FGU-Strong-HJB-Condition]]
- [[Mathlib-Integrable]]
- [[FGU-Strong-Transport-Condition]]
- [[FGU-Strong-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[FGU-Power-Growth-Assumption]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Power-Map]]
- [[Lp-Duality-Map]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Convolution]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]
- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Boundary-Extensions]]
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
- [[Torus-Weak-Derivative-Haar-Converse]]
- [[Cube-Torus-AE-Predicates]]
- [[Cube-Torus-AE-Equality]]
- [[Lp-Reflexive]]
- [[Reflexive-Product]]
- [[Torus-Sobolev-Reflexivity]]
- [[Cube-Test-To-Smooth-Periodic]]
- [[Cube-Torus-Bochner-Integral]]
- [[Cube-Torus-Lp-Membership]]
- [[Cube-Torus-Weak-Derivative-Equivalence]]
- [[Continuous-Norm-Rpow-Smul]]
- [[Convex-NonnegCone]]
- [[Cube-Torus-Extended-Lp-Norm]]
- [[Cube-Torus-Pointwise-Product]]
- [[Cube-Torus-Quotient-Round-Trip]]
- [[Eberlein-Smulian-Sequential]]
- [[Inner-Norm-Rpow-Smul-Sub-Nonneg]]
- [[IsClosed-NonnegCone]]
- [[Monotone-Operator-Nonnegative-Multiple]]
- [[Monotone-Operator-Restriction]]
- [[Monotone-Operator-Sum]]
- [[Nemytskii-Continuous]]
- [[Torus-Average-Convolution-Identification]]
- [[Torus-Poincare-Wirtinger]]
- [[Torus-Smooth-Convolution]]
- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Sobolev-Graph-Norm]]
- [[Torus-Weak-Derivative-Translation]]
- [[Weak-VI-On-TestSet-Of-Regularized-Weak-VI]]
- [[Weak-VI-Reflexive]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (152): `Even.pow_nonneg`, `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_lt_sum`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `Int.cast_abs`, `Int.one_le_abs`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.single_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_abs`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_div`, `add_le_add`, `add_le_add_left`, `add_le_add_right`, `add_mul`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `conj_trivial`, `div_eq_iff`, `div_eq_mul_inv`, `div_le_div_iff₀`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one`, `div_le_one_of_le₀`, `div_le_self`, `div_lt_self`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `exists_rat_btwn`, `inv_div`, `inv_injective`, `inv_nonneg`, `inv_one`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_div_iff₀`, `le_mul_of_one_le_left`, `le_mul_of_one_le_right`, `lt_div_iff₀`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_eq_zero`, `mul_ite`, `mul_le_mul`, `mul_le_mul_iff_left₀`, `mul_le_mul_iff_right₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_right`, `mul_le_of_le_one_left`, `mul_le_of_le_one_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_one_smul`, `neg_zero`, `nonneg_of_mul_nonneg_right`, `nsmul_eq_mul`, `one_div`, `one_div_le_one_div_of_le`, `one_div_mul_cancel`, `one_div_mul_eq_div`, `one_div_nonneg`, `one_div_pos`, `one_lt_mul_of_lt_of_le`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_sub`, `sq_nonneg`, `sub_add_cancel`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_iff_le_add`, `sub_le_sub`, `sub_mul`, `sub_neg`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`, `sum_apply`, `zero_add`, `zero_apply`, `zero_div`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (108): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.pow`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.flip_apply`, `Convex.linear_preimage`, `ConvexOn.le_slope_of_hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.toReal_rpow`, `Filter.Tendsto.norm`, `Filter.Tendsto.rpow_const_nhds_zero`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasLineDerivAt`, `HasLineDerivAt.tendsto_slope_zero_right`, `IsGreatest.pi_norm`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Monotone.convexOn_univ_of_deriv`, `NNReal.rpow_add_le_mul_rpow_add_rpow`, `PiLp.ext`, `PiLp.norm_apply_le`, `PiLp.norm_single`, `PiLp.proj_apply`, `Real.contDiff_cos`, `Real.continuous_rpow_const`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.div_rpow`, `Real.exp_lt_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.geom_mean_le_arith_mean2_weighted`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.one_le_rpow`, `Real.one_rpow`, `Real.pi_pos`, `Real.rpow_add`, `Real.rpow_add_one`, `Real.rpow_add_one'`, `Real.rpow_inv_rpow`, `Real.rpow_le_one`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_ge`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_mul`, `Real.rpow_neg`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `Real.rpow_zero`, `Real.young_inequality_of_nonneg`, `Real.zero_rpow`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `WithLp.ofLp_sum`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_pi`, `contDiff_piLp_apply`, `continuous_enorm`, `convexOn_rpow`, `enorm_zero`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `inner_sub_left`, `isBounded_iff_forall_norm_le`, `norm_add_le`, `norm_le_pi_norm`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sum_le`, `norm_zero`, `real_inner_self_eq_norm_mul_norm`, `real_inner_smul_left`, `tendsto_norm_cobounded_atTop`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_rpow_atTop`
- Mathlib.Basic (31): `ENNReal.HolderConjugate.one_le`, `ENNReal.inv_div`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.one_lt_ofReal`, `ENNReal.one_lt_top`, `ENNReal.sum_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_natCast`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `ENNReal.toReal_sum`, `ENNReal.top_div_of_ne_top`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.div_conj_eq_sub_one`, `Real.HolderConjugate.ennrealOfReal`, `Real.HolderConjugate.sub_one_mul_conj`, `Real.HolderConjugate.symm`, `Real.HolderTriple.ennrealOfReal`, `Real.HolderTriple.lt`, `Real.HolderTriple.pos`, `isEmpty_or_nonempty`
- Mathlib.Data (37): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Fintype.card_fin`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.ext`, `Set.finite_univ`, `Set.image_preimage_eq`, `Set.mem_inter_iff`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.pi.eq_1`, `Set.univ_inter`, `dotProduct_neg`, `dotProduct_smul`, `dotProduct_zero`, `eq_intCast`, `eq_natCast`, `smul_dotProduct`, `sub_dotProduct`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Pi.basisFun_apply`
- Mathlib.MeasureTheory (202): `AEMeasurable.add`, `AEMeasurable.add_const`, `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.div`, `AEMeasurable.max`, `AEMeasurable.min`, `AEMeasurable.of_eval`, `AEMeasurable.pow_const`, `AEMeasurable.prodMk`, `AddCircle.measurable_mk'`, `AddCircle.measurePreserving_mk`, `Continuous.compMeasurePreservingLp`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `IsOpen.measurableSet`, `Measurable.add_const`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.div`, `Measurable.ite`, `Measurable.max`, `Measurable.norm`, `Measurable.of_eval`, `Measurable.pow_const`, `Measurable.subtype_mk`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi'`, `MeasureTheory.AEEqFun.coeFn_zero_eq`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.piecewise`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.div_const`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_const`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.compMeasurePreserving.congr_simp`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_const`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.eval`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.neg`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.of_eval`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.zero`, `MeasureTheory.NullMeasurable.aemeasurable`, `MeasureTheory.NullMeasurableSet.congr`, `MeasureTheory.NullMeasurableSet.iUnion`, `MeasureTheory.NullMeasurableSet.inter`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_congr_norm_ae`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_mono_ae_real`, `MeasureTheory.eLpNorm_norm_rpow`, `MeasureTheory.eLpNorm_sum_le`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_div`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_norm_le_Lp_mul_Lq`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.lpNorm_add_le`, `MeasureTheory.lpNorm_const'`, `MeasureTheory.lpNorm_const_smul`, `MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal`, `MeasureTheory.lpNorm_nonneg`, `MeasureTheory.lpNorm_norm`, `MeasureTheory.lpNorm_one_eq_integral_norm`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_iff`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `Real.conjExponent.eq_1`, `Real.volume_pi_Ico`, `aemeasurable_const`, `aemeasurable_id`, `aestronglyMeasurable_of_tendsto_ae`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurable_const`, `measurable_id`, `measurable_of_Iio`, `measurable_pi_apply`, `measurable_subtype_coe`, `nullMeasurableSet_le`, `nullMeasurableSet_lt`, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
- Mathlib.Order (78): `Eq.ge`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.filter_mono`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.Tendsto.mono_left`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_atTop`, `Filter.mem_inf_of_right`, `Filter.mem_principal_self`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.tendsto_atTop_mono'`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `Set.mem_Ioo`, `Set.mem_iUnion`, `StrictMono.tendsto_atTop`, `WithTop.coe_le_coe`, `csInf_le`, `csSup_le`, `exists_lt_of_csInf_lt`, `inf_le_left`, `le_antisymm`, `le_csInf`, `le_max_left`, `le_max_right`, `le_min`, `le_of_eq`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_irrefl`, `lt_max_of_lt_left`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_self_iff_false`, `lt_trans`, `max_choice`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt`, `min_eq_right`, `min_le_iff`, `min_le_left`, `min_le_right`, `min_lt_iff`, `ne_of_gt`, `not_lt_of_ge`
- Mathlib.Topology (98): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `AntitoneOn.tendsto_nhdsGT`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.dotProduct`, `Continuous.finInsertNth`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.smulRight.congr_simp`, `ContinuousLinearMap.zero_comp`, `ContinuousMap.continuous_of_continuous_uncurry`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.sub`, `ContinuousWithinAt.continuousAt`, `ContinuousWithinAt.tendsto`, `DenseRange.induction_on`, `Equiv.tsum_eq`, `Filter.Tendsto.add`, `Filter.Tendsto.add_const`, `Filter.Tendsto.const_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div`, `Filter.Tendsto.max`, `Filter.Tendsto.mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.smul_const`, `Filter.Tendsto.squeeze'`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsClosed.preimage`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `QuotientAddGroup.isOpenQuotientMap_mk`, `WithTop.continuous_coe`, `closure_minimal`, `continuousOn_const`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_iff_seqContinuous`, `continuous_snd`, `eventually_gt_nhds`, `eventually_lt_nhds`, `ge_of_tendsto`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `interior_univ`, `isClosed_eq`, `isClosed_le`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `mem_closure_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_pi_nhds`, `tendsto_subtype_rng`, `tsum_congr`, `tsum_eq_single`

The proof also uses 1006 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
