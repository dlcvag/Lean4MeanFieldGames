---
note: "Adjoint-Conserved-Quantities"
lean_digest: "sha256:d81dd7d60388fa75c626369a2923d4bc8c0cb13357ccabe2c2d971f566bc8d22"
---

<!-- generated:start -->
# Proof of Conserved quantities of the adjoint method for first-order Hamilton–Jacobi equations

The record of the Lean proof of [[Adjoint-Conserved-Quantities]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.adjoint_conserved_quantity`, in `PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities`
- `PDEBase.FokkerPlanck.adjoint_hamiltonian_conserved`, in `PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero`, `Finset.sum_ite_eq`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `FunLike.coe_add`, `FunLike.coe_smul`, `Pi.single_apply`, `Prod.fst_sum`, `Prod.snd_sum`, `add_mul`, `add_zero`, `map_add`, `map_sum`, `mul_comm`, `mul_ite`, `mul_one`, `neg_eq_zero`, `one_ne_zero`, `smul_eq_mul`, `smul_zero`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`
- Mathlib.Analysis (70): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.comp_contDiffOn`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.mul`, `ContDiffOn.prodMk`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.fun_mul`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivAt.unique`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsSymmSndFDerivAt.eq`, `PiLp.ext`, `UniqueDiffOn.prod`, `WithLp.ofLp_sum`, `contDiffOn_const`, `contDiffOn_fst`, `contDiffOn_pi`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `hasDerivWithinAt_const`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `minSmoothness_of_isRCLikeNormedField`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (5): `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (22): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_rfl`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Icc_mem_nhds`, `Ioo_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`, `prod_mem_nhds`

The proof also uses 390 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
