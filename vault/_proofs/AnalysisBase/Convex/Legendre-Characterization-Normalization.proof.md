---
note: "Legendre-Characterization-Normalization"
lean_digest: "sha256:809507166e3108f429d4d128cce34000142f47d2e5d1ef435d0a26e32eab606f"
---

<!-- generated:start -->
# Proof of Normalization of the delta-type representation

The record of the Lean proof of [[Legendre-Characterization-Normalization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.orderReversingInvolution_symm_of_deltaFn_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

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

## Theorems used in the proof

- [[Legendre-Characterization-From-Delta-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Pi.single_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_le_add`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos`, `eq_of_sub_eq_zero`, `eq_sub_of_add_eq`, `inv_mul_cancel₀`, `inv_one`, `le_abs_self`, `map_sub`, `mul_inv_cancel₀`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_smul`, `smul_sub`, `smul_zero`, `sq_eq_zero_iff`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (11): `Continuous.inner`, `PiLp.continuousLinearEquiv_symm_apply`, `inner_add_right`, `inner_neg_right`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `norm_eq_zero`, `norm_pos_iff`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (26): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_bot_of_pos`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.coe_sub`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `Finset.mem_univ`, `Matrix.mulVec_mulVec`, `Matrix.mulVec_smul`, `Matrix.mulVec_sub`, `Matrix.mul_assoc`, `Matrix.mul_one`, `Matrix.one_mul`, `Matrix.one_mulVec`, `Matrix.smul_mulVec`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `Matrix.det_transpose`, `Matrix.ext`, `Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (21): `Eq.le`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `bot_le`, `eq_or_lt_of_le`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `ne_bot_of_le_ne_bot`, `ne_of_gt`, `ne_top_of_lt`, `not_le`, `top_ne_bot`, `top_unique`
- Mathlib.Topology (7): `Continuous.add`, `Continuous.lowerSemicontinuous`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.symm_apply_apply`, `EReal.continuous_coe_iff`, `continuous_const`, `continuous_id`

The proof also uses 388 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
