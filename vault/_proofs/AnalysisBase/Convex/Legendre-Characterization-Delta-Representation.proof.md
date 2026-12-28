---
note: "Legendre-Characterization-Delta-Representation"
lean_digest: "sha256:cfb0b3cdfd2c1e39343530a366a51ad3a752d5e0e2f73e182a9cf8ed6f518d54"
---

<!-- generated:start -->
# Proof of The action of an order-reversing involution on delta-type functions

The record of the Lean proof of [[Legendre-Characterization-Delta-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.orderReversingInvolution_deltaFn_affine_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

## Prerequisites

### Used in the statement

- [[Delta-And-Affine-Functions]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Euclidean-Legendre-Transform]]
- [[Extended-Real-Convex-Function]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]

### Used only in the proof

- [[Notation]]
- [[Convex-Envelope-Of-Infimum]]

## Theorems used in the proof

- [[Fundamental-Theorem-Affine-Geometry]]
- [[Order-Reversing-Involution-Delta-Affine]]
- [[Order-Reversing-Involution-Lattice-Identities]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (51): `LinearEquiv.injective`, `LinearEquiv.map_zero`, `LinearEquiv.symm_trans_self`, `LinearMap.comp.congr_simp`, `LinearMap.ext_ring`, `Prod.fst_add`, `Prod.snd_add`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_comm`, `add_le_add`, `add_smul`, `add_sub_cancel_left`, `add_zero`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `isUnit_iff_exists_inv`, `le_abs_self`, `map_add`, `map_sub`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_mul_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_eq_zero`, `smul_zero`, `sq_pos_of_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (21): `Continuous.inner`, `Convex.prod`, `LinearIsometryEquiv.apply_symm_apply`, `PiLp.ext`, `convex_Ici`, `convex_segment`, `convex_singleton`, `finrank_euclideanSpace_fin`, `geometric_hahn_banach_closed_point`, `inner_add_left`, `inner_add_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `left_mem_segment`, `norm_pos_iff`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `right_mem_segment`, `segment_eq_uIcc`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (24): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_bot_of_pos`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.top_add_of_ne_bot`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_singleton_iff`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (12): `AffineEquiv.map_vadd`, `AffineMap.lineMap_apply_module`, `LinearMap.injective_iff_surjective`, `LinearMap.pi_ext'`, `LinearMap.toMatrix'_comp`, `LinearMap.toMatrix'_id`, `LinearMap.toMatrix'_mulVec`, `Matrix.det_mul`, `Matrix.det_one`, `Module.finrank_prod`, `Module.finrank_self`, `mem_affineSpan_pair_iff_exists_lineMap_eq`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (41): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_iInter`, `StrictMono.tendsto_atTop`, `bot_le`, `eq_or_lt_of_le`, `iSup_bool_eq`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_of_le_of_ne`, `lt_trans`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt`, `max_self`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `subset_antisymm`, `top_ne_bot`, `top_unique`
- Mathlib.Topology (34): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.continuousAt`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.lowerSemicontinuous`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.symm_apply_apply`, `EReal.continuous_coe_iff`, `IsClosed.preimage`, `IsClosed.prod`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.tendsto_subseq`, `LowerSemicontinuous.isClosed_epigraph`, `continuous_add`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_snd`, `isClosed_Ici`, `isClosed_iInter`, `isClosed_singleton`, `isSeqClosed_iff_isClosed`, `le_of_tendsto_of_tendsto`, `lowerSemicontinuous_iff_isClosed_preimage`, `tendsto_nhds_unique`

The proof also uses 617 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
