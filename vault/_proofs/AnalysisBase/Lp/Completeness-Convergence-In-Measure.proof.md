---
note: "Completeness-Convergence-In-Measure"
lean_digest: "sha256:f896c5f16e69996efe8a8bfbdff791bfe7c1a5e245dc00cc86f98188f8b6be65"
---

<!-- generated:start -->
# Proof of Completeness of Convergence in Measure

The record of the Lean proof of [[Completeness-Convergence-In-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure`, in `AnalysisBase.Lp.MeasureComplements`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `add_le_add`, `div_pos`, `exists_pow_lt_of_lt_one`, `half_pos`, `inv_inv`, `lt_add_one`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `one_div_pow`, `one_le_two`, `one_mul`, `pos_iff_ne_zero`, `pow_add`, `pow_le_pow_of_le_one`, `pow_le_pow_right'`, `pow_ne_zero`, `pow_pos`, `pow_succ'`, `sub_add_sub_cancel`, `zero_le`
- Mathlib.Analysis (4): `ENNReal.tsum_geometric`, `Real.norm_eq_abs`, `cauchySeq_of_le_geometric_two`, `dist_le_of_le_geometric_two_of_tendsto₀`
- Mathlib.Basic (7): `ENNReal.add_halves`, `ENNReal.exists_inv_two_pow_lt`, `ENNReal.half_pos`, `ENNReal.inv_le_inv`, `ENNReal.inv_pow`, `ENNReal.mul_inv_cancel`, `ENNReal.one_sub_inv_two`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_iUnion₂`, `Set.mem_ofPred`, `Set.mem_union`
- Mathlib.MeasureTheory (13): `Measurable.abs`, `Measurable.indicator`, `Measurable.sub`, `MeasurableSet.compl`, `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`, `MeasureTheory.tendstoInMeasure_iff_norm`, `measurableSet_le`, `measurable_const`, `measurable_of_tendsto_metrizable`
- Mathlib.Order (22): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_atTop`, `Filter.limsup_eq_iInf_iSup_of_nat`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.tendsto_add_atTop_nat`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iInter`, `Set.mem_iUnion`, `StrictMono.id_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_rfl`, `lt_of_le_of_lt`, `not_le`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (6): `ENNReal.tendsto_nhds_zero`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `Real.dist_eq`, `cauchySeq_tendsto_of_complete`, `tendsto_pi_nhds`

The proof also uses 343 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
