---
note: "Viscous-HJ-Classical-Comparison-Time-Dependent"
lean_digest: "sha256:f1bc6d00487af266c1ac57174ba5956f29b41b8f2914ec14155e3195ebffb1c1"
---

<!-- generated:start -->
# Proof of Classical comparison principle for time-dependent viscous Hamilton–Jacobi equations

The record of the Lean proof of [[Viscous-HJ-Classical-Comparison-Time-Dependent]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent`, in `PDEBase.HamiltonJacobi.ClassicalComparison`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Finset.sum_le_sum`, `Int.floor_le`, `Int.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `abs_lt`, `abs_nonneg`, `abs_of_pos`, `add_zero`, `div_one`, `div_pos`, `half_pos`, `le_abs_self`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_le_neg`, `neg_le_of_abs_le`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`, `two_pos`, `zero_apply`, `zero_smul`
- Mathlib.Analysis (28): `ContDiff.clm_apply`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.sub`, `Continuous.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_add`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.div`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `IsLocalMin.hasDerivAt_eq_zero`, `Real.norm_eq_abs`, `contDiff_const`, `convex_Ico`, `convex_Ioo`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `strictAntiOn_of_deriv_neg`
- Mathlib.Data (4): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.eventually_of_mem`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.mem_Icc`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (28): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.smul`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Iio_mem_nhds`, `Ioo_mem_nhds`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `Metric.continuousOn_iff`, `Metric.eventually_nhds_iff`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `continuous_snd`, `interior_Ico`, `interior_Ioo`, `isCompact_univ_pi`

The proof also uses 407 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
