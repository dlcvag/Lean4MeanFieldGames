---
note: "Distance-To-Boundary-Eikonal"
lean_digest: "sha256:65337932acd6a110078790b194fbf0639f8bf6ef387f5a5510ac3c6684f529c1"
---

<!-- generated:start -->
# Proof of The distance to the boundary solves the eikonal equation

The record of the Lean proof of [[Distance-To-Boundary-Eikonal]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalDistance`
- `PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded`, in `PDEBase.HamiltonJacobi.EikonalDistance`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `abs_of_nonneg`, `abs_of_pos`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg`, `zero_add`
- Mathlib.Analysis (12): `PiLp.norm_single`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `inner_neg_right`, `inner_smul_right`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_pos_iff`, `norm_smul`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `NNReal.coe_one`
- Mathlib.Data (10): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.ne_empty`, `Set.Subset.antisymm`, `Set.empty_subset`, `Set.not_nonempty_iff_eq_empty`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (16): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LT.lt.le`, `Set.compl_univ`, `le_max_left`, `le_max_of_le_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (20): `Bornology.IsBounded.subset_closedBall`, `Filter.Tendsto.add`, `IsClosed.exists_infDist_eq_dist`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `LipschitzWith.dist_le_mul`, `Metric.eventually_nhds_iff`, `Metric.infDist_le_dist_of_mem`, `Metric.infDist_le_infDist_add_dist`, `Metric.infDist_zero_of_mem`, `Real.dist_eq`, `dist_comm`, `frontier_subset_iff_isClosed`, `isClopen_iff`, `isClosed_frontier`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 385 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
