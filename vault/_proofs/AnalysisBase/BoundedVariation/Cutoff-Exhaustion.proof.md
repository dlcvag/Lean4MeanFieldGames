---
note: "Cutoff-Exhaustion"
lean_digest: "sha256:46cdbbbc1c60539c6f1189210a54b7488e94cfedb8476b7a6839594df0ae064c"
---

<!-- generated:start -->
# Proof of Increasing cutoff exhaustion of an open set

The record of the Lean proof of [[Cutoff-Exhaustion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.exists_cutoff_exhaustion`, in `AnalysisBase.BoundedVariation.CutoffExhaustion`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.prod_eq_zero`, `Finset.prod_nonneg`, `Finset.prod_range_succ`, `Finset.sum_nonneg`, `Finset.sum_range_succ`, `add_zero`, `le_add_of_nonneg_right`, `mul_nonneg`, `sub_le_self`, `sub_nonneg`, `sub_self`, `sub_zero`
- Mathlib.Analysis (5): `ContDiff.mul`, `ContDiff.sub`, `ContDiff.sum`, `contDiff_const`, `contDiff_prod`
- Mathlib.Data (10): `Finset.le_sup`, `Finset.mem_range`, `Nat.cast_one`, `Nat.le_induction`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_iUnion₂`, `Set.mem_range_self`, `Set.subset_inter`, `Set.union_subset`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.Logic (1): `Function.sometimes_spec`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`
- Mathlib.Topology (25): `CompactExhaustion.exists_mem_nhds`, `CompactExhaustion.isCompact`, `HasCompactSupport.add`, `HasCompactSupport.mul_right`, `HasCompactSupport.zero`, `IsCompact.elim_nhds_subcover`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.isOpenMap_subtype_val`, `IsOpen.locallyCompactSpace`, `IsOpen.mem_nhds`, `IsOpen.mem_nhdsSet`, `IsOpenMap.image_mem_nhds`, `continuous_subtype_val`, `eventually_nhds_iff`, `exists_isOpen_superset_and_isCompact_closure`, `isClosed_closure`, `isOpen_biUnion`, `subset_closure`, `tsupport_add`, `tsupport_mul_subset_left`, `tsupport_zero`

The proof also uses 229 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
