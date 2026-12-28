---
note: "ABGU-Theorem-Linking-Potential-To-MFP"
lean_digest: "sha256:0992c8eb734b23aa07078dfd6977351fb2cfe378f325de3f593596d6d134b46c"
---

<!-- generated:start -->
# Proof of Linking Lemma, from the potential to the game (Lemma 2.4 (i))

The record of the Lean proof of [[ABGU-Theorem-Linking-Potential-To-MFP]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `RankingMFPChallenge.Theorems.linking_potential_to_mfp`, in `Papers.AlmadehBakaryanGomesUcer2026.LinkingForward`

## Prerequisites

### Used in the statement

- [[ABGU-Boundary-Data]]
- [[ABGU-Lagrangian]]
- [[ABGU-Rectangle]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Reference-Potential]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Reconstructed-Value]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Hamiltonian-Momentum-Derivative-Bijective]]
- [[Rectangle-C2-Partial-Derivatives]]
- [[Rectangle-Parametric-Integrals]]
- [[Rectangle-Slice-FTC]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (53): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_apply`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_div_of_nonneg_right`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_pos_iff_of_pos_right`, `div_self`, `le_abs_self`, `le_div_iff₀`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_neg_of_neg_of_pos`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_apply`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_apply`, `smul_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (75): `Asymptotics.isLittleO_iff`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.prodMk`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.div`, `ContDiffOn.div_const`, `ContDiffOn.mul`, `ContDiffOn.neg`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContDiffOn.sub`, `ContinuousLinearMap.hasFDerivWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.fun_sub`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.unique`, `HasDerivWithinAt.comp_hasFDerivWithinAt`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.differentiableWithinAt`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasFDerivWithinAt.congr`, `HasFDerivWithinAt.fderivWithin`, `HasFDerivWithinAt.fun_add`, `HasFDerivWithinAt.fun_mul`, `HasFDerivWithinAt.mul`, `HasFDerivWithinAt.neg`, `HasFDerivWithinAt.prodMk`, `HasFDerivWithinAt.sub`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `UniqueDiffWithinAt.eq_deriv`, `contDiffOn_const`, `contDiffOn_fst`, `contDiffOn_snd`, `contDiffOn_succ_iff_derivWithin`, `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`, `contDiffOn_zero`, `contDiff_const`, `contDiff_fst`, `contDiff_one_iff_deriv`, `contDiff_snd`, `exists_hasDerivAt_eq_slope`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_id'`, `hasDerivAt_iff_isLittleO`, `hasDerivWithinAt_const`, `hasDerivWithinAt_univ`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `hasFDerivWithinAt_iff_isLittleO`, `norm_fst_le`, `norm_snd_le`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (8): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.mapsTo_univ`, `Set.mem_prod`, `Set.mem_sdiff`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Function.Bijective.existsUnique`
- Mathlib.MeasureTheory (8): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.intervalIntegrable`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_same`, `intervalIntegral.integral_zero`
- Mathlib.Order (36): `Eq.subset`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `IsGreatest.bddAbove`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `StrictMono.injective`, `StrictMono.lt_iff_lt`, `StrictMono.orderIsoOfSurjective_self_symm_apply`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `max_eq_right`, `max_le`, `max_le_iff`, `min_eq_right`, `min_le_left`, `ne_of_gt`, `subset_rfl`
- Mathlib.Topology (44): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.div`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.smul`, `ContinuousWithinAt.add`, `ContinuousWithinAt.eq_1`, `ContinuousWithinAt.prodMk`, `ContinuousWithinAt.tendsto_nhdsWithin`, `Filter.Tendsto.abs`, `Filter.Tendsto.sub`, `Ioo_mem_nhds`, `OrderIso.continuous`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`, `continuousOn_fst`, `continuousWithinAt_fst`, `continuousWithinAt_snd`, `continuous_const`, `continuous_id`, `eventually_gt_nhds`, `eventually_lt_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_order`

The proof also uses 491 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
