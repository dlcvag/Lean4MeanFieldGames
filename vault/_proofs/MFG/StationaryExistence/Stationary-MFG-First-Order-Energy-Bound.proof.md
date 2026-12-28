---
note: "Stationary-MFG-First-Order-Energy-Bound"
lean_digest: "sha256:88665c2db637d08d619879008376692b4812b8e845409653e503132c63e6c011"
---

<!-- generated:start -->
# Proof of First-order energy estimate for a stationary mean-field game

The record of the Lean proof of [[Stationary-MFG-First-Order-Energy-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.StationaryExistence.stationary_first_order_energy_bound`, in `MFG.StationaryExistence.FirstOrderEnergy`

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

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_le`, `abs_mul`, `abs_nonneg`, `add_apply`, `add_zero`, `le_abs_self`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `neg_add_cancel`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `smul_apply`, `sq`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (28): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.sub`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `differentiableAt_const`, `fderiv_comp_add_right`, `fderiv_fun_const`, `fderiv_fun_mul`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`
- Mathlib.Data (15): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (23): `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.probReal_univ`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`
- Mathlib.Order (5): `LE.le.trans`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `le_of_not_gt`
- Mathlib.Topology (15): `Continuous.add`, `Continuous.comp`, `Continuous.finInsertNth`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `IsCompact.prod`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 426 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
