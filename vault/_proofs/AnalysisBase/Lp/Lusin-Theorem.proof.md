---
note: "Lusin-Theorem"
lean_digest: "sha256:7e5a0f6f799b090cc4a7cab045c6504832f7ff3c16b366703066366834c0b8ef"
---

<!-- generated:start -->
# Proof of Lusin's Theorem

The record of the Lean proof of [[Lusin-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lusin_theorem`, in `AnalysisBase.Lp.Lusin`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_le_add`, `mul_ne_zero`, `pow_ne_zero`, `zero_lt_one`
- Mathlib.Analysis (1): `ENNReal.tsum_geometric_two`
- Mathlib.Basic (5): `ENNReal.add_halves`, `ENNReal.div_mul_cancel`, `ENNReal.div_ne_zero`, `ENNReal.half_lt_self`, `ENNReal.one_ne_top`
- Mathlib.Data (8): `Nat.cast_zero`, `Set.ext`, `Set.iInter_subset`, `Set.inter_subset_left`, `Set.mem_range_self`, `Set.mem_union`, `Set.sdiff_iInter`, `Set.union_subset`
- Mathlib.MeasureTheory (7): `IsOpen.measurableSet`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasurableSet.inter`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`
- Mathlib.Order (9): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iInter`, `Set.sdiff_subset`, `lt_min`, `min_le_left`, `min_le_right`, `ne_top_of_le_ne_top`
- Mathlib.Topology (9): `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.union`, `TopologicalSpace.IsTopologicalBasis.continuousOn_iff`, `TopologicalSpace.IsTopologicalBasis.isOpen`, `TopologicalSpace.exists_seq_basis`, `isClosed_iInter`

The proof also uses 122 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
