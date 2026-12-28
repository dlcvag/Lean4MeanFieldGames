---
note: "Periodic-C1-Poincare-Sharp"
lean_digest: "sha256:813f345a784255ea2cfaa820456d9e0468ca3a2ea65435dcde17d4cbae8d8d38"
---

<!-- generated:start -->
# Proof of Sharp Poincaré–Wirtinger inequality for C¹ periodic functions on the unit cell

The record of the Lean proof of [[Periodic-C1-Poincare-Sharp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.periodic_c1_poincare_sharp`, in `AnalysisBase.Sobolev.PeriodicC1Wirtinger`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Periodic-C1-Wirtinger-Unit-Period]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Fin.sum_univ_succ`, `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Pi.single_eq_of_ne`, `Pi.single_eq_of_ne'`, `Pi.single_eq_same`, `add_sub_cancel`, `add_zero`, `mul_add`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (27): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.sub`, `Continuous.clm_apply`, `Continuous.clm_comp`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub_const`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.fderiv`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_pi`, `contDiff_snd`, `deriv_sub_const_fun`, `hasDerivAt_const`, `hasDerivAt_id`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.toReal_one`
- Mathlib.Data (12): `Fin.cons_succ`, `Fin.cons_zero`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.insertNth_zero'`, `Fin.update_cons_zero`, `Finset.univ_eq_empty`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ_pi`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Logic (3): `Function.update_congr`, `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (33): `Continuous.intervalIntegrable`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.integrableOn_compact`, `IntervalIntegrable.add`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.piFinSuccAbove_symm_apply`, `MeasurableSet.univ_pi`, `MeasureTheory.Measure.real_def`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_prod`, `MeasureTheory.setIntegral_prod_swap`, `MeasureTheory.volume_pi_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Real.volume_Icc`, `intervalIntegrable_const`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `measurableSet_Icc`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `Set.mem_Icc`, `le_of_not_gt`
- Mathlib.Topology (14): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `IsCompact.prod`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_pi`, `continuous_snd`, `isCompact_univ_pi`
- TauCeti.Analysis (2): `contDiff_integral_Icc_of_contDiff`, `hasFDerivAt_integral_Icc_of_contDiff`

The proof also uses 378 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
