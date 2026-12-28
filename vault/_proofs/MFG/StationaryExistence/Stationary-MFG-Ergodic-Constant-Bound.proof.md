---
note: "Stationary-MFG-Ergodic-Constant-Bound"
lean_digest: "sha256:b1c1e10641b2f3e31318d68df4e0fb0fd9546930d7de9c945049eb218667f363"
---

<!-- generated:start -->
# Proof of Two-sided bound on the ergodic constant of a stationary mean-field game

The record of the Lean proof of [[Stationary-MFG-Ergodic-Constant-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.StationaryExistence.abs_ergodicConstant_le`, in `MFG.StationaryExistence.FirstOrderEnergy`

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

- [[Stationary-MFG-Ergodic-Constant-Upper-Bound]]
- [[Stationary-MFG-First-Order-Energy-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Even.pow_nonneg`, `Finset.sum_eq_zero`, `Finset.sum_nonneg`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_le`, `add_zero`, `div_pos`, `even_two_mul`, `le_abs_self`, `mul_nonneg`, `neg_le_of_abs_le`, `neg_neg_of_pos`, `one_mul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (22): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`
- Mathlib.Data (15): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (23): `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.probReal_univ`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `csSup_le`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Topology (14): `Continuous.add`, `Continuous.comp`, `Continuous.finInsertNth`, `Continuous.mul`, `Continuous.pow`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `IsCompact.prod`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 375 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
