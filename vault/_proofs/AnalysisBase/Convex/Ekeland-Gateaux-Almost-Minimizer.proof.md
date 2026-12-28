---
note: "Ekeland-Gateaux-Almost-Minimizer"
lean_digest: "sha256:f4e151497e4683b07614d92387152d7dec53f6bc9d5b06cd6e54c328ca8fb65c"
---

<!-- generated:start -->
# Proof of Ekeland's variational principle for Gâteaux-differentiable functions

The record of the Lean proof of [[Ekeland-Gateaux-Almost-Minimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.ekeland_gateaux_sqrt`, in `AnalysisBase.Convex.EkelandTemamComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Ekeland-Variational-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `abs_le`, `add_zero`, `le_inv_mul_iff₀`, `le_of_mul_le_mul_left`, `map_neg`, `mul_nonneg`, `neg_eq_zero`, `sub_add_cancel_left`, `sub_eq_zero_of_eq`, `zero_add`, `zero_smul`
- Mathlib.Analysis (9): `ContinuousLinearMap.opNorm_le_bound`, `HasDerivAt.tendsto_slope_zero_right`, `Real.mul_self_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_pos`, `dist_eq_norm`, `norm_neg`, `norm_smul`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_range_self`
- Mathlib.Order (3): `LT.lt.le`, `csInf_le`, `le_of_not_gt`
- Mathlib.Topology (4): `dist_nonneg`, `dist_self`, `eventually_nhdsWithin_of_forall`, `ge_of_tendsto`

The proof also uses 186 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
