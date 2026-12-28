---
note: "Lipschitz-Derivative-Zero-Set"
lean_digest: "sha256:783364aafbdf3f0e9d29570c02c2dd29aee3d58c9a245cad3dbe83392823d4bf"
---

<!-- generated:start -->
# Proof of Zero derivative of a locally Lipschitz map on its zero set

The record of the Lean proof of [[Lipschitz-Derivative-Zero-Set]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz`, in `AnalysisBase.Lp.LipschitzLevelSets`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Nat.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `Set.mem_add`, `Set.mem_smul_set`, `abs_of_pos`, `add_pos'`, `add_sub_cancel_left`, `div_one`, `div_pos`, `lt_div_iff₀`, `map_neg`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (14): `Asymptotics.isLittleO_iff`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `HasFDerivAt.isLittleO`, `LipschitzOnWith.ae_differentiableWithinAt`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`
- Mathlib.Data (5): `Finset.countable_toSet`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_iUnion₂`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (11): `Besicovitch.ae_tendsto_measure_inter_div`, `IsClosed.measurableSet`, `IsOpen.measurableSet`, `MeasureTheory.Measure.eventually_nonempty_inter_smul_of_density_one`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_ball_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `Metric.measure_ball_pos`, `measurableSet_ball`
- Mathlib.Order (12): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_Iio`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (15): `ContinuousLinearMap.ext`, `IsCompact.elim_nhds_subcover`, `IsOpen.mem_nhds`, `LipschitzOnWith.mono`, `LocallyLipschitz.continuous`, `Metric.mem_closedBall`, `Metric.mem_nhds_iff`, `continuous_const`, `interior_mem_nhds`, `interior_subset`, `isClosed_eq`, `isOpen_Iio`, `isOpen_interior`, `mem_nhdsWithin`, `nhdsWithin_Ioi_neBot`

The proof also uses 352 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
