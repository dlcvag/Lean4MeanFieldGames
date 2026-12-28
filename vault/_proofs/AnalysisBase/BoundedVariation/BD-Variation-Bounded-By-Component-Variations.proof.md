---
note: "BD-Variation-Bounded-By-Component-Variations"
lean_digest: "sha256:dcd89c68014b01aeb910d76cea18bdb812a254740d864c6f02b8490a880194d3"
---

<!-- generated:start -->
# Proof of Total deformation is at most the sum of the component variations

The record of the Lean proof of [[BD-Variation-Bounded-By-Component-Variations]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_insert`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `add_le_add`, `sq_abs`, `sq_nonneg`
- Mathlib.Analysis (9): `ContDiff.continuous_fderiv`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `EuclideanSpace.norm_eq`, `HasCompactSupport.fderiv_apply`, `PiLp.ext`, `Real.sqrt_le_one`, `contDiff_infty`, `contDiff_piLp'`
- Mathlib.Basic (2): `ENNReal.ofReal_add_le`, `ENNReal.ofReal_zero`
- Mathlib.Data (4): `Finset.induction_on`, `Finset.mem_univ`, `Nat.cast_one`, `Set.iUnion_subset`
- Mathlib.MeasureTheory (6): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_finsetSum`
- Mathlib.Order (5): `LE.le.trans`, `Set.mem_iUnion`, `iSup_le`, `le_iSup`, `le_rfl`
- Mathlib.Topology (7): `IsCompact.of_isClosed_subset`, `closure_minimal`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `isClosed_iUnion_of_finite`, `isClosed_tsupport`, `isCompact_iUnion`

The proof also uses 161 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
