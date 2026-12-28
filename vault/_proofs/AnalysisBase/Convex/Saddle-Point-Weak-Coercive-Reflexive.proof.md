---
note: "Saddle-Point-Weak-Coercive-Reflexive"
lean_digest: "sha256:7cba48cfd5a6a6f37528703a9dac88635d604b755bce0900b0d48cc773e60965"
---

<!-- generated:start -->
# Proof of Weakly coercive saddle-point theorem in reflexive spaces

The record of the Lean proof of [[Saddle-Point-Weak-Coercive-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive`, in `AnalysisBase.Convex.MinimaxCoercive`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Convex-Weak-LSC]]
- [[Eberlein-Smulian-Sequential]]
- [[Minimax-One-Sided-Coercive]]
- [[Saddle-Point-Iff-Primal-Dual-Optimal]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `mul_le_mul_of_nonneg_left`, `neg_neg`
- Mathlib.Analysis (2): `ConcaveOn.neg`, `mem_closedBall_zero_iff`
- Mathlib.Data (17): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.le_neg`, `EReal.neg_le`, `EReal.neg_le_neg_iff`, `EReal.neg_lt_neg_iff`, `EReal.toReal_coe`, `EReal.toReal_le_toReal`, `Nat.cast_zero`, `Set.ext`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.range_subset_iff`
- Mathlib.Order (27): `Filter.Tendsto.comp`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Iic_bot`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `StrictMono.tendsto_atTop`, `iInf_le`, `iInf₂_le_of_le`, `iSup_congr_Prop`, `iSup₂_le`, `isSaddlePointOn_value`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iInf₂`, `le_iSup₂`, `le_iSup₂_of_le`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `ne_top_of_le_ne_top`, `not_le`, `top_le_iff`
- Mathlib.Topology (13): `Bornology.IsBounded.subset`, `Filter.Tendsto.liminf_eq`, `IsClosed.inter`, `IsGLB.mem_closure`, `LowerSemicontinuous.isClosed_preimage`, `Metric.isBounded_closedBall`, `isClosed_empty`, `isClosed_iInter`, `isClosed_univ`, `lowerSemicontinuousOn_iff_preimage_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`, `mem_closure_iff_seq_limit`, `upperSemicontinuousOn_iff_preimage_Ici`

The proof also uses 234 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
