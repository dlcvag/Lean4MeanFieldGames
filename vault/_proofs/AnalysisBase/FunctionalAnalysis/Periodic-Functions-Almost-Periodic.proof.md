---
note: "Periodic-Functions-Almost-Periodic"
lean_digest: "sha256:04e25424f4e565d2f96bc3e53bc373006ac06659beb98d300d4354691485453f"
---

<!-- generated:start -->
# Proof of Periodic functions and finite sums of periodic functions are almost periodic

The record of the Lean proof of [[Periodic-Functions-Almost-Periodic]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_periodic_scale`, in `AnalysisBase.FunctionalAnalysis.AlmostPeriodic`
- `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_isPeriodic`, in `AnalysisBase.FunctionalAnalysis.AlmostPeriodic`
- `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_sum_of_periodic_scale`, in `AnalysisBase.FunctionalAnalysis.AlmostPeriodic`

## Prerequisites

### Used in the statement

- [[Almost-Periodic-Function]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_insert`, `Int.floor_le`, `Int.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `add_halves`, `add_lt_add`, `add_sub_add_left_eq_sub`, `div_lt_div_iff₀`, `div_lt_iff₀`, `div_pos`, `exists_nat_gt`, `half_pos`, `le_div_iff₀`, `neg_neg_of_pos`, `one_mul`, `zero_lt_one`
- Mathlib.Analysis (2): `PiLp.ext`, `dist_eq_norm`
- Mathlib.Data (7): `Finset.induction_on`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Nat.cast_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `StrictMono.comp`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `strictMono_id`
- Mathlib.Topology (21): `BoundedContinuousFunction.dist_le`, `BoundedContinuousFunction.ext`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsClosed.mem_of_tendsto`, `IsCompact.image`, `IsCompact.tendsto_subseq`, `Metric.continuous_iff`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `Metric.uniformContinuous_iff`, `UniformContinuous.add`, `dist_comm`, `dist_triangle`, `isClosed_closure`, `isCompact_iff_isSeqCompact`, `isCompact_univ_pi`, `subset_closure`, `tendsto_const_nhds`, `uniformContinuous_const`

The proof also uses 280 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
