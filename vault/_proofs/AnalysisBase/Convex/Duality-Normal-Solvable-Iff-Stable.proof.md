---
note: "Duality-Normal-Solvable-Iff-Stable"
lean_digest: "sha256:68109883b59d17db24d8c2cec56e2626178061151047c623e1a30d8ee599ddfb"
---

<!-- generated:start -->
# Proof of Equivalence of normality with solvability and stability in duality

The record of the Lean proof of [[Duality-Normal-Solvable-Iff-Stable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.normal_solvable_iff_stable`, in `AnalysisBase.Convex.Lagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]
- [[Biconjugate]]
- [[Convexity-Epigraph]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `add_zero`, `inv_mul_cancel₀`, `inv_pos`, `map_add`, `map_zero`, `mul_assoc`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg`, `one_mul`, `one_smul`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_zero`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (2): `Convex.closure`, `geometric_hahn_banach_point_closed`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (15): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.coe_zero`, `EReal.neg_le_neg_iff`, `EReal.sub_top`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_iff_forall_notMem`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (26): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_Iio`, `bot_le`, `eq_or_lt_of_le`, `iInf_le`, `iInf_lt_iff`, `iSup_le`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iSup`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_top`, `lt_of_le_of_lt`, `lt_of_not_ge`, `not_le_of_gt`, `not_lt_bot`, `not_lt_of_ge`, `not_top_lt`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.continuousAt`, `Continuous.lowerSemicontinuous`, `Continuous.sub`, `ContinuousAt.lowerSemicontinuousAt`, `ContinuousLinearMap.coprod_comp_inl_inr`, `EReal.continuous_coe_iff`, `Iio_mem_nhds`, `LowerSemicontinuous.lowerSemicontinuousAt`, `WeakDual.eval_continuous`, `continuous_const`, `isClosed_closure`, `lowerSemicontinuous_const`, `lowerSemicontinuous_iSup`, `mem_closure_iff_nhds`, `prod_mem_nhds`, `subset_closure`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
