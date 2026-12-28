---
note: "Strict-Extrema-Stability-Space-Time"
lean_digest: "sha256:ddfed8069320e005246cbca7ffc7dafd468dcfd207db3fba56524681ec0988cd"
---

<!-- generated:start -->
# Proof of Stability of strict local maxima on an open space-time set

The record of the Lean proof of [[Strict-Extrema-Stability-Space-Time]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime`, in `PDEBase.HamiltonJacobi.ViscosityStability`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Right.add_pos_of_nonneg_of_pos`, `abs_lt`, `abs_sub_comm`, `div_pos`, `exists_nat_one_div_lt`, `half_lt_self`, `half_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_div_le_one_div_of_le`, `sub_eq_zero_of_eq`, `sub_pos`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.trans`, `Set.eq_empty_or_nonempty`, `Set.mem_univ`, `Set.mk_mem_prod`
- Mathlib.Order (17): `Filter.Frequently.of_forall`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (24): `Continuous.continuousOn`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `TendstoLocallyUniformlyOn.continuousOn`, `dist_self`, `eventually_nhdsWithin_iff`, `isCompact_sphere`, `isOpen_univ`, `tendstoLocallyUniformlyOn_iff_forall_isCompact`

The proof also uses 262 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
