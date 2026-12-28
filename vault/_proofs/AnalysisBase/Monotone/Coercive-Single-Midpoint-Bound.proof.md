---
note: "Coercive-Single-Midpoint-Bound"
lean_digest: "sha256:33896a5bfded5f0f397e5d90ed6bccb3dabc25bf29b4bfbc5c0cd8c4eecfd802"
---

<!-- generated:start -->
# Proof of Radius bound from the variational inequality at one midpoint

The record of the Lean proof of [[Coercive-Single-Midpoint-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint`, in `AnalysisBase.Monotone.CoerciveBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Coercivity-Filter-Eventually-Iff]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `abs_le`, `div_zero`, `le_div_iff₀`, `map_neg`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_neg_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Analysis (5): `ContinuousLinearMap.le_opNorm`, `Real.norm_ofNat`, `norm_nonneg`, `norm_smul`, `norm_sub_le`
- Mathlib.Data (5): `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (10): `Filter.Tendsto.eventually_ge_atTop`, `LE.le.trans`, `LT.lt.le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `lt_or_ge`

The proof also uses 239 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
