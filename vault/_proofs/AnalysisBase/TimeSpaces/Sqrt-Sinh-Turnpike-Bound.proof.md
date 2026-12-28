---
note: "Sqrt-Sinh-Turnpike-Bound"
lean_digest: "sha256:5c821b3fa7004739baaf7c745451bc57ba0339158f629b00e6304ad28ce11ab3"
---

<!-- generated:start -->
# Proof of Sinh turnpike bound for the square root of a supersolution

The record of the Lean proof of [[Sqrt-Sinh-Turnpike-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.sqrt_sinh_turnpike_bound`, in `AnalysisBase.TimeSpaces.SinhComparison`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Sinh-Turnpike-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_zero`, `div_one`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `pow_pos`, `sq_nonneg`, `sq_pos_of_pos`, `sub_zero`, `zero_pow`
- Mathlib.Analysis (29): `ContDiffAt.comp_contDiffWithinAt`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.mono`, `ContDiffOn.sub`, `ContDiffWithinAt.add`, `DifferentiableAt.hasDerivAt`, `DifferentiableOn.mono`, `DifferentiableWithinAt.differentiableAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.div`, `IsOpen.uniqueDiffOn`, `Real.contDiffAt_sqrt`, `Real.continuous_sqrt`, `Real.hasDerivAt_sqrt`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_pos`, `Real.sqrt_sq`, `contDiffOn_const`, `contDiffWithinAt_const`, `derivWithin_of_isOpen`, `deriv_sub_const`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_subset_left`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.Tendsto.mono_left`, `Filter.inter_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`, `subset_trans`
- Mathlib.Topology (22): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `ContinuousAt.preimage_mem_nhds`, `ContinuousAt.tendsto`, `ContinuousOn.add`, `ContinuousOn.continuousWithinAt`, `ContinuousOn.mono`, `ContinuousWithinAt.continuousAt`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.sub`, `IsOpen.mem_nhds`, `continuousAt_id`, `continuousOn_const`, `continuous_const`, `continuous_pow`, `eventually_nhdsWithin_iff`, `isOpen_Ioi`, `isOpen_iff_mem_nhds`, `le_of_tendsto_of_tendsto`, `nhdsWithin_le_nhds`

The proof also uses 348 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
