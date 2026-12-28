---
note: "Almost-Critical-Minimizing-Sequence"
lean_digest: "sha256:f89caecab53d861db9b6cab038527830757c7c946d07bfeed007b48a19e2cb6b"
---

<!-- generated:start -->
# Proof of An almost-critical minimizing sequence

The record of the Lean proof of [[Almost-Critical-Minimizing-Sequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.almost_critical_minimizing_sequence`, in `AnalysisBase.Convex.Ekeland`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Ekeland-Variational-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_zero`, `div_pos`, `le_inv_mul_iff₀`, `map_neg`, `mul_nonneg`, `sub_add_cancel_left`, `zero_add`, `zero_smul`
- Mathlib.Analysis (9): `ContinuousLinearMap.opNorm_le_bound`, `HasDerivAt.tendsto_slope_zero_right`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `dist_eq_norm`, `norm_neg`, `norm_nonneg`, `norm_smul`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_range_self`, `Set.range_nonempty`
- Mathlib.Order (5): `LT.lt.le`, `csInf_le`, `exists_lt_of_csInf_lt`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (7): `Filter.Tendsto.add`, `dist_nonneg`, `dist_self`, `eventually_nhdsWithin_of_forall`, `ge_of_tendsto`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 231 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
