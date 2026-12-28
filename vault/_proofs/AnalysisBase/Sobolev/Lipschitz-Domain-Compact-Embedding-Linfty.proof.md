---
note: "Lipschitz-Domain-Compact-Embedding-Linfty"
lean_digest: "sha256:5beef29a14fa85525bb2f512293fa750477e18bbc0264501e38da39988874496"
---

<!-- generated:start -->
# Proof of Compact embedding of $W^{1,p}$ into $L^\infty$ on a bounded Lipschitz domain, $p > n + 1$

The record of the Lean proof of [[Lipschitz-Domain-Compact-Embedding-Linfty]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_isCompactOperator_valueTop_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzMorreyCompact`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Sobolev-Restriction-Open-Sets]]

## Theorems used in the proof

- [[Lipschitz-Domain-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg`, `Pi.sub_apply`, `abs_le`, `div_lt_one`, `div_zero`, `inv_zero`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `one_mul`, `sub_zero`, `tsub_pos_of_lt`, `zero_le`, `zero_lt_one`
- Mathlib.Analysis (13): `ENNReal.rpow_ne_top_of_nonneg`, `IsCompactOperator.comp_clm`, `Real.norm_eq_abs`, `Real.rpow_inv_rpow`, `Real.rpow_lt_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `dist_eq_norm`, `dist_zero_right`, `finrank_euclideanSpace_fin`, `isCompactOperator_iff_isCompact_closure_image_ball`, `norm_nonneg`
- Mathlib.Basic (7): `ENNReal.mul_ne_top`, `ENNReal.natCast_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_top`, `Set.Finite.to_subtype`
- Mathlib.Data (8): `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_range`, `Set.iUnion_congr_Prop`, `Set.mem_iUnion₂`, `Set.mem_range`, `Set.subset_univ`
- Mathlib.MeasureTheory (14): `Bornology.IsBounded.measure_lt_top`, `BoundedContinuousFunction.coeFn_toLp`, `IsOpen.measurableSet`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.antitone`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_le_of_ae_bound`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.measure_ne_top`
- Mathlib.Order (13): `Filter.EventuallyEq.of_eq`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iUnion`, `le_of_not_gt`, `le_top`, `lt_of_le_of_lt`
- Mathlib.Topology (23): `Bornology.IsBounded.isCompact_closure`, `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.norm_coe_le_norm`, `HolderWith.dist_le`, `IsCompact.totallyBounded`, `MemHolder.holderWith`, `Metric.dist_mem_uniformity`, `Metric.equicontinuousAt_iff`, `Metric.mem_ball`, `Metric.totallyBounded_iff`, `Subtype.dist_eq`, `TopologicalSpace.Opens.isOpen`, `TotallyBounded.isCompact_of_isClosed`, `TotallyBounded.subset`, `continuous_subtype_val`, `dist_comm`, `dist_nonneg`, `isClosed_closure`, `isCompact_iff_compactSpace`, `isOpen_univ`, `subset_closure`, `totallyBounded_closure`, `totallyBounded_iff_subset`
- TauCeti.Analysis (11): `TauCeti.HolderSpace.memHolder`, `TauCeti.HolderSpace.norm_eq_holderNorm`, `TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le`, `TauCeti.HolderSpace.toBoundedContinuousFunction_apply`, `TauCeti.W1p.coe_ofExponentLE`, `TauCeti.W1p.ofExponentLE_add`, `TauCeti.W1p.ofExponentLE_smul`, `TauCeti.W1p.value_ae_eq_morreyEmbedding`, `TauCeti.W1p.value_ofExponentLE_ae`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.nnHolderNorm_le_holderNorm`

The proof also uses 372 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
