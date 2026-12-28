---
note: "Strict-Extrema-Stability"
lean_digest: "sha256:d1e71d9f329169022479a5fd3af0b02b2ed4fd1f4e8e2f8010d64e28d08fc2a2"
---

<!-- generated:start -->
# Proof of Stability of strict local extrema under locally uniform convergence

The record of the Lean proof of [[Strict-Extrema-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax`, in `PDEBase.HamiltonJacobi.StrictExtremaStability`
- `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax`, in `PDEBase.HamiltonJacobi.StrictExtremaStability`
- `PDEBase.HamiltonJacobi.eventually_exists_isLocalMin_in_ball_of_strictLocalMin`, in `PDEBase.HamiltonJacobi.StrictExtremaStability`
- `PDEBase.HamiltonJacobi.exists_isLocalMin_subseq_tendsto_of_strictLocalMin`, in `PDEBase.HamiltonJacobi.StrictExtremaStability`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Right.add_pos_of_nonneg_of_pos`, `abs_lt`, `abs_sub_comm`, `add_le_add`, `div_le_div₀`, `div_pos`, `exists_nat_one_div_lt`, `half_lt_self`, `half_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `sub_eq_zero_of_eq`, `sub_pos`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`, `Set.Subset.trans`, `Set.eq_empty_or_nonempty`, `Set.mem_univ`
- Mathlib.Order (22): `Filter.Frequently.of_forall`, `Filter.eventually_atTop`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `StrictMono.injective`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (27): `Continuous.continuousOn`, `Continuous.neg`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `TendstoLocallyUniformlyOn.continuousOn`, `dist_neg_neg`, `dist_self`, `eventually_nhdsWithin_iff`, `isCompact_sphere`, `isOpen_univ`, `tendstoLocallyUniformlyOn_iff_forall_isCompact`, `tendstoLocallyUniformlyOn_univ`, `tendstoLocallyUniformly_iff_forall_isCompact`

The proof also uses 286 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
