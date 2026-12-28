---
note: "Order-Reversing-Involution-Delta-Affine"
lean_digest: "sha256:75a669b40f6420c149d96094f7cd6c807102eb3f291ff5cb8771d0bf34107654"
---

<!-- generated:start -->
# Proof of An order-reversing involution exchanges delta-type and affine functions

The record of the Lean proof of [[Order-Reversing-Involution-Delta-Affine]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.orderReversingInvolution_deltaFn_exists_affineFn`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`
- `AnalysisBase.Convex.orderReversingInvolution_affineFn_exists_deltaFn`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`

## Prerequisites

### Used in the statement

- [[Delta-And-Affine-Functions]]
- [[Extended-Real-Convex-Function]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Affine-Minorant-Representation]]
- [[Affine-Minorant-Exists]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_le_add`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `sq_pos_of_pos`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (13): `Continuous.inner`, `Convex.prod`, `LinearIsometryEquiv.apply_symm_apply`, `convex_Ici`, `convex_empty`, `convex_singleton`, `convex_univ`, `inner_add_right`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `norm_pos_iff`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (21): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_bot_of_pos`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.top_add_of_ne_bot`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_singleton_iff`
- Mathlib.Order (32): `Eq.le`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_iInter`, `bot_le`, `eq_or_lt_of_le`, `exists_lt_of_lt_csSup`, `iSup_le`, `le_antisymm`, `le_csSup`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_bot_of_le_ne_bot`, `ne_of_gt`, `ne_top_of_lt`, `not_le`, `top_ne_bot`, `top_unique`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.comp`, `Continuous.lowerSemicontinuous`, `Continuous.prodMk`, `EReal.continuous_coe_iff`, `IsClosed.preimage`, `IsClosed.prod`, `LowerSemicontinuous.isClosed_epigraph`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_Ici`, `isClosed_iInter`, `isClosed_singleton`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 366 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
