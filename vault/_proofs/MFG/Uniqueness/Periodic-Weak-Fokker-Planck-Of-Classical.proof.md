---
note: "Periodic-Weak-Fokker-Planck-Of-Classical"
lean_digest: "sha256:390bba54d1967e6fcb6b1f2ebd8c69347361f8168b00ff4f8b0d2b58ae8c9056"
---

<!-- generated:start -->
# Proof of Classical periodic Fokker–Planck implies weak spacetime formulation

The record of the Lean proof of [[Periodic-Weak-Fokker-Planck-Of-Classical]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_weakFP_of_classical`, in `MFG.Uniqueness.TimeDependent`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Torus-C1-Cell-Integration-By-Parts]]
- [[Periodic-Cell-Laplacian-IBP-C2]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `add_mul`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_sub`, `neg_eq_zero`, `one_le_two`, `one_ne_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (28): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.contDiff`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.deriv`, `HasDerivAt.fun_mul`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `PiLp.continuous_toLp`, `PiLp.ext`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_prodMk_right`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (26): `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_congr_fun`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (2): `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`
- Mathlib.Topology (11): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 313 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
