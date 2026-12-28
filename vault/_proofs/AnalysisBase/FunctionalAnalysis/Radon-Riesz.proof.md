---
note: "Radon-Riesz"
lean_digest: "sha256:cc22ad60fd360bcb576fabdf22820ac47c6a08dbb27128b5aed337571b7b60d7"
---

<!-- generated:start -->
# Proof of The Radon–Riesz property

The record of the Lean proof of [[Radon-Riesz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le`, in `AnalysisBase.FunctionalAnalysis.RadonRiesz`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Mathlib-Uniform-Convex-Space]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Real.ringHom_apply`, `add_pos`, `div_eq_inv_mul`, `div_le_div_of_nonneg_left`, `div_pos`, `half_lt_self`, `half_pos`, `inv_mul_le_iff₀`, `inv_nonneg`, `le_abs_self`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_pos`, `neg_eq_zero`, `one_mul`, `smul_add`, `smul_sub`, `sub_eq_zero_of_eq`, `two_pos`, `zero_add`
- Mathlib.Analysis (8): `ContinuousLinearMap.le_opNorm`, `dist_eq_norm`, `dist_zero_right`, `exists_dual_vector`, `exists_forall_closed_ball_dist_add_le_two_sub`, `norm_pos_iff`, `norm_smul_of_nonneg`, `norm_zero`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (12): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (4): `Filter.Tendsto.add`, `Ioi_mem_nhds`, `Metric.tendsto_atTop`, `tendsto_const_nhds`

The proof also uses 238 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
