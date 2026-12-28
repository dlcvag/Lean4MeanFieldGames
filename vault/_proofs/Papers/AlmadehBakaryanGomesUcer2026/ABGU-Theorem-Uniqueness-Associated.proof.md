---
note: "ABGU-Theorem-Uniqueness-Associated"
lean_digest: "sha256:11643081db8a593dd68acf158cc01d40b62f23eba51fee0287d3d3f01621ac4a"
---

<!-- generated:start -->
# Proof of Uniqueness for the associated problem (Theorem 1.2)

The record of the Lean proof of [[ABGU-Theorem-Uniqueness-Associated]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `RankingMFPChallenge.Theorems.uniqueness_associated`, in `Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated`

## Prerequisites

### Used in the statement

- [[ABGU-Boundary-Data]]
- [[ABGU-Lagrangian]]
- [[ABGU-Rectangle]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Reference-Potential]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Hamiltonian-Assumption]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Hamiltonian-Momentum-Derivative-Bijective]]
- [[Perspective-Gradient-Monotone]]
- [[Rectangle-C2-Partial-Derivatives]]
- [[Rectangle-Const-Of-Zero-Partials]]
- [[Rectangle-Eq-Zero-Of-Integral-Zero]]
- [[Rectangle-Integration-By-Parts-Zero-Boundary]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (51): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_apply`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_div_of_nonneg_right`, `div_left_inj'`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_pos_iff_of_pos_right`, `le_abs_self`, `le_div_iff₀`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_neg_of_neg_of_pos`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_apply`, `neg_div`, `neg_eq_zero`, `neg_injective`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_apply`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_pos`, `sub_self`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (62): `Asymptotics.isLittleO_iff`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.div`, `ContDiffOn.mul`, `ContDiffOn.neg`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContDiffOn.sub`, `ContinuousLinearMap.hasFDerivWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.unique`, `HasDerivWithinAt.derivWithin`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasFDerivWithinAt.congr`, `HasFDerivWithinAt.mul`, `HasFDerivWithinAt.neg`, `HasFDerivWithinAt.prodMk`, `HasFDerivWithinAt.sub`, `Real.norm_eq_abs`, `StrictConvexOn.convexOn`, `StrictMonoOn.strictConvexOn_of_deriv`, `UniqueDiffOn.prod`, `contDiffOn_fst`, `contDiffOn_snd`, `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`, `contDiffOn_zero`, `contDiff_fst`, `contDiff_one_iff_deriv`, `contDiff_snd`, `convex_univ`, `exists_hasDerivAt_eq_slope`, `fderivWithin_congr`, `fderivWithin_const_apply`, `fderivWithin_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_isLittleO`, `hasDerivWithinAt_univ`, `hasFDerivWithinAt_iff_isLittleO`, `norm_fst_le`, `norm_snd_le`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.mapsTo_univ`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Function.Bijective.existsUnique`
- Mathlib.MeasureTheory (8): `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.integral_add`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`
- Mathlib.Order (23): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `IsGreatest.bddAbove`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `StrictMono.injective`, `StrictMono.lt_iff_lt`, `StrictMono.monotone`, `StrictMono.orderIsoOfSurjective_self_symm_apply`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_irrefl`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `max_le_iff`, `ne_of_gt`
- Mathlib.Topology (33): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.div`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.smul`, `ContinuousOn.sub`, `ContinuousWithinAt.add`, `ContinuousWithinAt.eq_1`, `ContinuousWithinAt.prodMk`, `ContinuousWithinAt.tendsto_nhdsWithin`, `Filter.Tendsto.abs`, `Filter.Tendsto.sub`, `IsOpen.prod`, `OrderIso.continuous`, `continuousOn_const`, `continuousOn_fst`, `continuousWithinAt_fst`, `continuousWithinAt_snd`, `eventually_gt_nhds`, `eventually_lt_nhds`, `isOpen_Ioo`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_order`

The proof also uses 456 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
