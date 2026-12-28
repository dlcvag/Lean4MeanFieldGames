---
note: "Weak-VI-Reflexive"
lean_digest: "sha256:85a21027ae668dcba1b80e76dbce2b69d99add12c3d9e361240f66297dd80579"
---

<!-- generated:start -->
# Proof of Weak variational inequality on a reflexive space

The record of the Lean proof of [[Weak-VI-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.exists_weak_vi`, in `AnalysisBase.Monotone.VariationalInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Weak-VI-Polytope]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `LinearEquiv.apply_symm_apply`, `LinearEquiv.injective`, `LinearEquiv.symm_apply_apply`, `abs_le`, `div_zero`, `le_div_iff₀`, `map_neg`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_neg_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Analysis (15): `ContinuousLinearMap.le_opNorm`, `Convex.closure`, `Convex.inter`, `Convex.toWeakSpace_closure`, `Filter.hasBasis_cobounded_norm`, `NormedSpace.isCompact_closure_of_isBounded`, `Real.norm_ofNat`, `convexHull_min`, `convex_closedBall`, `convex_convexHull`, `dist_zero_right`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `subset_convexHull`
- Mathlib.Data (13): `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_insert_self`, `Function.Surjective.range_eq`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_subset_left`, `Set.preimage_image_eq`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (13): `Filter.HasBasis.eventually_iff`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.eventually_inf_principal`, `LE.le.trans`, `LT.lt.le`, `Set.mem_iInter`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `lt_or_ge`
- Mathlib.Topology (13): `Bornology.IsBounded.subset`, `Continuous.sub`, `ContinuousLinearMap.ext`, `IsClosed.closure_eq`, `IsClosed.inter`, `IsCompact.inter_iInter_nonempty`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `WeakBilin.eval_continuous`, `continuous_const`, `isClosed_closure`, `isClosed_le`, `subset_closure`

The proof also uses 314 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
