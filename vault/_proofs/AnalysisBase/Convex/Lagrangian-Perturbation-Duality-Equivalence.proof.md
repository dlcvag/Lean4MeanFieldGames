---
note: "Lagrangian-Perturbation-Duality-Equivalence"
lean_digest: "sha256:817255b328673344ee85460f68977da2adc2286513d13565185b4cf5f52e148a"
---

<!-- generated:start -->
# Proof of Equivalence of perturbation duality and Lagrangian minimax duality

The record of the Lean proof of [[Lagrangian-Perturbation-Duality-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangianPerturbation_duality_eq`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Perturbation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `add_zero`, `div_lt_iff₀`, `inv_mul_cancel₀`, `inv_pos`, `lt_add_one`, `map_add`, `map_sub`, `map_zero`, `mul_lt_mul_of_pos_left`, `mul_neg_of_pos_of_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg`, `neg_neg_of_pos`, `neg_pos`, `one_mul`, `smul_eq_mul`, `smul_zero`, `sub_neg`, `sub_nonpos`, `sub_pos`, `zero_add`, `zero_sub`
- Mathlib.Analysis (3): `ConcaveOn.neg`, `LinearMap.dualEmbedding_surjective`, `geometric_hahn_banach_point_closed`
- Mathlib.Data (13): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_sub`, `EReal.neg_le_neg_iff`, `EReal.sub_le_sub`, `EReal.sub_top`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_or_nonempty`, `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (32): `LE.le.trans`, `LT.lt.ne'`, `bot_le`, `eq_or_lt_of_le`, `iInf_congr`, `iInf_le`, `iInf₂_le`, `iSup_bot`, `iSup_congr`, `iSup_congr_Prop`, `iSup_le`, `iSup_le_iff`, `iSup_of_empty'`, `iSup_prod`, `iSup₂_le`, `iSup₂_le_iff`, `le_antisymm`, `le_iInf`, `le_iInf₂`, `le_iSup`, `le_iSup₂_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `not_top_lt`, `sSup_empty`, `top_le_iff`
- Mathlib.Topology (15): `Continuous.continuousOn`, `Continuous.neg`, `ContinuousOn.lowerSemicontinuousOn`, `IsClosed.inter`, `IsClosed.prod`, `LowerSemicontinuous.isClosed_preimage`, `LowerSemicontinuousOn.add`, `LowerSemicontinuousOn.comp`, `StrongDual.toStrongDual_toWeakDual`, `UpperSemicontinuousOn.neg`, `continuous_fst`, `continuous_snd`, `isClosed_induced_iff`, `isClosed_univ`, `lowerSemicontinuous_restrict_iff`

The proof also uses 330 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
