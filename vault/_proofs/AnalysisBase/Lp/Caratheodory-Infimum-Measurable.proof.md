---
note: "Caratheodory-Infimum-Measurable"
lean_digest: "sha256:067bcac433211b3ed411f2ca0d68f3a6165e723618189920a7eb24f5c8d3dd5f"
---

<!-- generated:start -->
# Proof of Measurable infima and minimizing selections for Carathéodory functions

The record of the Lean proof of [[Caratheodory-Infimum-Measurable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.caratheodory_infimum_measurable`, in `AnalysisBase.Lp.CaratheodoryFunctions`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `add_halves`, `add_le_add`, `add_lt_add`, `div_pos`, `half_pos`, `inv_pow`, `one_div`, `pow_nonneg`, `pow_pos`, `pow_succ`
- Mathlib.Analysis (6): `Real.norm_ofNat`, `cauchySeq_of_le_geometric`, `dist_zero_right`, `norm_inv`, `norm_pow`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Basic (1): `imp_iff_not_or`
- Mathlib.Data (10): `Nat.cast_one`, `Nat.cast_zero`, `Nat.find_spec`, `Set.Countable.to_subtype`, `Set.Nonempty.to_subtype`, `Set.ext`, `Set.forall_mem_range`, `Set.mem_compl_iff`, `Set.mem_inter_iff`, `Set.mem_union`
- Mathlib.MeasureTheory (13): `Measurable.comp`, `Measurable.iInf`, `Measurable.prodMk`, `MeasurableSet.compl`, `MeasurableSet.const`, `MeasurableSet.inter`, `MeasurableSet.union`, `measurableSet_eq_fun`, `measurable_find`, `measurable_from_nat`, `measurable_from_prod_countable_left`, `measurable_id`, `measurable_of_tendsto_metrizable`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LE.le.trans_lt`, `LT.lt.le`, `ciInf_le`, `le_antisymm`, `le_ciInf`, `le_of_lt`, `le_of_max_le_left`, `le_of_max_le_right`, `le_of_not_gt`
- Mathlib.Topology (20): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.tendsto`, `Dense.ciInf'`, `IsClosed.mem_of_tendsto`, `IsCompact.exists_isMinOn`, `IsCompact.inter`, `IsCompact.isClosed`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_closure_range_iff`, `Metric.tendsto_atTop`, `TopologicalSpace.denseRange_denseSeq`, `TopologicalSpace.exists_countable_dense`, `cauchySeq_tendsto_of_complete`, `continuous_subtype_val`, `dist_comm`, `dist_triangle`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 327 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
