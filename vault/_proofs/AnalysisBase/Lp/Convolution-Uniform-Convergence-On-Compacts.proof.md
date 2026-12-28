---
note: "Convolution-Uniform-Convergence-On-Compacts"
lean_digest: "sha256:470bd0a90924bd382cbae05af823214e1eaff1c4a6c74d82f01284b4ac3634b6"
---

<!-- generated:start -->
# Proof of Uniform convergence of mollifications on compact sets

The record of the Lean proof of [[Convolution-Uniform-Convergence-On-Compacts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts`, in `AnalysisBase.Lp.Mollification`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Right.add_pos_of_nonneg_of_pos`, `add_sub_cancel`, `add_zero`, `div_le_iff₀`, `div_lt_div_of_pos_right`, `half_lt_self`, `half_pos`, `one_lt_two`
- Mathlib.Analysis (4): `HasCompactSupport.contDiff_convolution_left`, `MeasureTheory.dist_convolution_le`, `dist_eq_norm`, `mem_closedBall_zero_iff`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`
- Mathlib.Order (9): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans`, `le_of_not_gt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (16): `Continuous.continuousOn`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `IsCompact.add`, `IsCompact.of_isClosed_subset`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.closedBall_subset_ball`, `Metric.mem_ball`, `Metric.mem_closedBall_self`, `Metric.tendstoUniformlyOn_iff`, `Metric.uniformContinuousOn_iff`, `dist_comm`, `gt_mem_nhds`, `isClosed_tsupport`, `subset_closure`, `tendsto_const_nhds`

The proof also uses 223 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
