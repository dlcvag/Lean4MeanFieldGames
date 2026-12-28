---
note: "Legendre-Characterization-From-Delta-Representation"
lean_digest: "sha256:4d42d2a5e1175641f20e831efc2a2cf47f3b3612567e49fec062bded9648de8c"
---

<!-- generated:start -->
# Proof of An order-reversing involution is determined by its action on delta-type functions

The record of the Lean proof of [[Legendre-Characterization-From-Delta-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.orderReversingInvolution_of_deltaFn_rep`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation`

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
- [[Proper-Function]]

## Theorems used in the proof

- [[Order-Reversing-Involution-Lattice-Identities]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `add_le_add`, `add_zero`, `conj_trivial`, `div_one`, `le_div_iff₀'`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (11): `Convex.prod`, `EuclideanSpace.inner_eq_star_dotProduct`, `PiLp.continuousLinearEquiv_symm_apply`, `convex_Ici`, `convex_empty`, `convex_singleton`, `convex_univ`, `inner_add_left`, `inner_smul_left`, `inner_zero_right`, `real_inner_comm`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (27): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_bot_of_pos`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.sub_top`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`, `Matrix.smul_mulVec`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (25): `Eq.le`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_iInter`, `bot_le`, `eq_or_lt_of_le`, `iSup_eq_bot`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `ne_bot_of_le_ne_bot`, `ne_of_gt`, `ne_top_of_lt`, `not_le`, `top_ne_bot`, `top_unique`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.lowerSemicontinuous`, `Continuous.prodMk`, `IsClosed.preimage`, `IsClosed.prod`, `LowerSemicontinuous.isClosed_epigraph`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_Ici`, `isClosed_iInter`, `isClosed_singleton`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 335 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
