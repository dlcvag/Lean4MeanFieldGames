---
note: "Distance-Function-Gradient-Norm-One"
lean_digest: "sha256:1dc8a5c17b37830a82b6cb5f54ddb1c0305826e953f79793637dcec0ce037a1f"
---

<!-- generated:start -->
# Proof of The distance to a compact set has gradient of norm one off the set

The record of the Lean proof of [[Distance-Function-Gradient-Norm-One]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.ae_differentiableAt_and_norm_fderiv_infDist_eq_one`, in `AnalysisBase.GeometricMeasure.DistanceLevelSets`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `add_sub_cancel`, `add_sub_cancel_left`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_zero`, `one_smul`, `sub_eq_zero_of_eq`, `sub_smul`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (19): `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasFDerivAt.comp_hasDerivAt`, `LipschitzWith.ae_differentiableAt`, `Real.norm_of_nonneg`, `UniqueDiffWithinAt.eq_deriv`, `dist_eq_norm`, `hasDerivAt_id`, `hasDerivAt_mul_const`, `hasDerivWithinAt_const`, `norm_fderiv_le_of_lipschitz`, `norm_smul`, `uniqueDiffOn_Icc`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (3): `IsClosed.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.ae_restrict_iff'`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (6): `IsClosed.notMem_iff_infDist_pos`, `IsCompact.exists_infDist_eq_dist`, `IsCompact.isClosed`, `Metric.infDist_le_dist_of_mem`, `Metric.infDist_le_infDist_add_dist`, `Metric.lipschitz_infDist_pt`

The proof also uses 238 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
