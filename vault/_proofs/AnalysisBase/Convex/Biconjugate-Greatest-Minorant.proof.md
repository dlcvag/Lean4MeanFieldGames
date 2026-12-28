---
note: "Biconjugate-Greatest-Minorant"
lean_digest: "sha256:2e0673981cec1aeb8752f9ba2b0f2f200f1bb3d55f9d5aa539f4a7b934afa573"
---

<!-- generated:start -->
# Proof of The biconjugate as the greatest minorant

The record of the Lean proof of [[Biconjugate-Greatest-Minorant]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.biconjugate_greatest_minorant`, in `AnalysisBase.Convex.Biconjugation`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]
- [[Biconjugate]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `map_add`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (2): `convex_iInter`, `convex_univ`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.sub_le_sub`, `EReal.sub_top`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (12): `LT.lt.ne`, `bot_le`, `iSup_le`, `iSup_le_iff`, `iSup_mono`, `le_iSup`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_le_of_lt`, `ne_bot_of_le_ne_bot`, `ne_top_of_le_ne_top`
- Mathlib.Topology (5): `Continuous.lowerSemicontinuous`, `Continuous.sub`, `EReal.continuous_coe_iff`, `continuous_const`, `lowerSemicontinuous_iSup`

The proof also uses 196 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
