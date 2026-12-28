---
note: "ConcaveOn-Log-Rpow"
lean_digest: "sha256:a4348763d59f81605ea52289a7494ffe8f6847524171efa54e4119d9ccce9be0"
---

<!-- generated:start -->
# Proof of Concavity of powers of the logarithm on a half-line

The record of the Lean proof of [[ConcaveOn-Log-Rpow]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.concaveOn_Ici_log_rpow`, in `AnalysisBase.Lp.RegularityInequalities`
- `AnalysisBase.Lp.exists_pos_concaveOn_log_rpow`, in `AnalysisBase.Lp.RegularityInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_zero`, `inv_pos_of_pos`, `mul_inv_rev`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `neg_sub`, `one_div`, `pow_one`, `sq`, `zero_lt_one`
- Mathlib.Analysis (21): `ConcaveOn.subset`, `ContinuousOn.rpow_const`, `HasDerivAt.const_mul`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul`, `HasDerivAt.rpow_const`, `Real.continuousOn_log`, `Real.exp_lt_one_iff`, `Real.exp_neg`, `Real.exp_pos`, `Real.hasDerivAt_log`, `Real.log_exp`, `Real.log_lt_log`, `Real.one_le_exp`, `Real.rpow_add`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `concaveOn_of_hasDerivWithinAt2_nonpos`, `convex_Ici`, `convex_Ioi`, `hasDerivAt_inv`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Order (10): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioi_subset_Ici_self`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`
- Mathlib.Topology (2): `ContinuousOn.mono`, `interior_Ici`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
