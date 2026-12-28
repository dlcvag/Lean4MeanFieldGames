---
note: "Cone-Strong-Duality-Coercive"
lean_digest: "sha256:786cbfcac7066913e92a077da84265702f6d83435aa79fe79d8ee5e1ac36941f"
---

<!-- generated:start -->
# Proof of Strong duality and attainment for coercive cone-constrained programs

The record of the Lean proof of [[Cone-Strong-Duality-Coercive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive`, in `AnalysisBase.Convex.ConeConstraints`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]
- [[Subdifferential]]

## Theorems used in the proof

- [[Cone-Constraint-Sets-Closed-Convex]]
- [[Cone-Slater-Stability]]
- [[Convex-Weak-LSC]]
- [[Eberlein-Smulian-Sequential]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Submodule.zero_mem`, `add_sub_cancel_left`, `div_le_iff₀`, `map_add`, `map_neg`, `neg_apply`, `neg_neg_iff_pos`, `neg_neg_of_pos`, `smul_eq_mul`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_sub`
- Mathlib.Analysis (1): `mem_closedBall_zero_iff`
- Mathlib.Data (10): `EReal.bot_lt_coe`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_toReal`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_preimage`, `Set.range_subset_iff`
- Mathlib.Geometry (1): `PointedCone.smul_mem`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (20): `Filter.Tendsto.comp`, `LE.le.trans`, `LT.lt.le`, `Set.Iic_top`, `Set.mem_Iic`, `StrictMono.tendsto_atTop`, `iInf_le`, `iInf₂_le`, `iSup₂_le`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iInf₂`, `le_iSup₂`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Topology (10): `Bornology.IsBounded.subset`, `Filter.Tendsto.liminf_eq`, `IsClosed.inter`, `IsGLB.mem_closure`, `Metric.isBounded_closedBall`, `interior_subset`, `isClosed_empty`, `lowerSemicontinuousOn_iff_preimage_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`, `mem_closure_iff_seq_limit`

The proof also uses 272 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
