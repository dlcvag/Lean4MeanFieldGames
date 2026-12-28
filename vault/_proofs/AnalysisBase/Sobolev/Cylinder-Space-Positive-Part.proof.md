---
note: "Cylinder-Space-Positive-Part"
lean_digest: "sha256:e0c334ee57c65f07a69d19b3dea6ad8aad81459a689a0058ed869bf1d032ccb9"
---

<!-- generated:start -->
# Proof of Positive part, negative part, and absolute value for weak spatial derivatives on the cylinder

The record of the Lean proof of [[Cylinder-Space-Positive-Part]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_space_positive_part`, in `AnalysisBase.Sobolev.CylinderLattice`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cylinder-Smooth-Chain-Rule]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_zero`, `add_mul`, `add_zero`, `div_inv_eq_mul`, `div_le_one`, `div_neg_self`, `div_one`, `div_pos`, `even_two_mul`, `inv_pow`, `mul_assoc`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos_of_neg_of_neg`, `neg_mul`, `neg_neg`, `neg_nonneg`, `neg_nonpos`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `pow_pos`, `sq_abs`, `sq_nonneg`, `sq_pos_of_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_div`, `zero_pow`
- Mathlib.Analysis (31): `ContDiff.continuous`, `HasDerivAt.add_const`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.sqrt`, `HasDerivAt.sub_const`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.union`, `Real.abs_le_sqrt`, `Real.continuous_sqrt`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.sqrt_inv`, `Real.sqrt_le_iff`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `contDiff_one_iff_deriv`, `hasDerivAt_const`, `hasDerivAt_pow`, `hasDerivWithinAt_const`, `hasDerivWithinAt_univ`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (19): `Continuous.comp_aestronglyMeasurable`, `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (35): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Iic_union_Ici`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_Iio`, `Set.mem_Ioi`, `Set.self_mem_Ici`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_of_not_ge`, `lt_or_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `min_self`, `ne_of_gt`, `not_lt`, `not_lt_of_ge`
- Mathlib.Topology (18): `Continuous.add`, `Continuous.comp`, `Continuous.div`, `Continuous.min`, `Continuous.pow`, `Continuous.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.div`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Filter.Tendsto.pow`, `Filter.Tendsto.sub`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `continuous_const`, `continuous_id`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 393 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
