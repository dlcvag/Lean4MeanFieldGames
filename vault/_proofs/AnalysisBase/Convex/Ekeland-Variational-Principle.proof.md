---
note: "Ekeland-Variational-Principle"
lean_digest: "sha256:2ea317cc98ba7a7325ab400c8ce59d34982c963fb0c61bf8dc55b5c254d2c87d"
---

<!-- generated:start -->
# Proof of Ekeland's variational principle

The record of the Lean proof of [[Ekeland-Variational-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.ekeland_variational_principle`, in `AnalysisBase.Convex.Ekeland`
- `AnalysisBase.Convex.ekeland_variational_principle_real`, in `AnalysisBase.Convex.Ekeland`

## Prerequisites

### Used in the statement

- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Right.add_pos_of_nonneg_of_pos`, `add_le_add`, `add_zero`, `div_lt_iff₀`, `div_pos`, `exists_nat_gt`, `le_of_mul_le_mul_left`, `lt_div_iff₀`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_pos`, `neg_neg_of_pos`
- Mathlib.Data (18): `EReal.add_ne_top`, `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_nonneg`, `EReal.coe_toReal`, `EReal.toReal_add`, `EReal.toReal_coe`, `EReal.toReal_le_toReal`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.le_induction`, `Set.ext`, `Set.image_subset_range`, `Set.mem_preimage`
- Mathlib.Order (17): `BddBelow.mono`, `Filter.eventually_atTop`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.mem_Iic`, `csInf_le`, `exists_lt_of_csInf_lt`, `iInf_le`, `le_iInf`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_bot_of_le_ne_bot`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Topology (18): `Continuous.dist`, `Continuous.lowerSemicontinuous`, `Continuous.mul`, `IsClosed.mem_of_tendsto`, `IsClosed.preimage`, `LowerSemicontinuous.add`, `LowerSemicontinuous.isClosed_preimage`, `Metric.cauchySeq_iff'`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_id`, `continuous_subtype_val`, `dist_comm`, `dist_nonneg`, `dist_pos`, `dist_self`, `dist_triangle`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 233 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
