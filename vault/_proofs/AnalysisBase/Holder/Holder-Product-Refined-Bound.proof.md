---
note: "Holder-Product-Refined-Bound"
lean_digest: "sha256:c3e2f9b63e138df6d83d7cfa4b54bfef294f2621b8f1f13e7e40021a924f6399"
---

<!-- generated:start -->
# Proof of The refined product bound in $C^{0,\alpha}$

The record of the Lean proof of [[Holder-Product-Refined-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.norm_holderSpace_compBilinear_refined_le`, in `AnalysisBase.Holder.ParabolicInterpolation`
- `AnalysisBase.Holder.norm_holderSpace_smul_refined_le`, in `AnalysisBase.Holder.ParabolicInterpolation`

## Prerequisites

### Used in the statement

- [[Holder-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `add_le_add`, `add_nonneg`, `add_zero`, `map_sub`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_left`, `mul_nonneg`, `neg_zero`, `sub_apply`, `zero_add`
- Mathlib.Analysis (6): `ContinuousLinearMap.le_opNorm₂`, `ContinuousLinearMap.opNorm_lsmul_le`, `Real.rpow_nonneg`, `dist_eq_norm`, `norm_add_le`, `norm_nonneg`
- Mathlib.Basic (3): `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Order (2): `LE.le.trans`, `LE.le.trans_eq`
- Mathlib.Topology (7): `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `HolderWith.dist_le`, `HolderWith.nnholderNorm_le`, `MemHolder.holderWith`, `dist_nonneg`, `holderOnWith_univ`
- TauCeti.Analysis (4): `TauCeti.HolderSpace.coe_toBoundedContinuousFunction`, `TauCeti.HolderSpace.memHolder`, `TauCeti.HolderSpace.norm_def`, `TauCeti.HolderSpace.toBoundedContinuousFunction_apply`
- TauCeti.Topology (1): `HolderOnWith.of_dist_le`

The proof also uses 159 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
