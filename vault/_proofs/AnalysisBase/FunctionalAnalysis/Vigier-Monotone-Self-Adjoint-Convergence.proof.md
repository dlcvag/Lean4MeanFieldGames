---
note: "Vigier-Monotone-Self-Adjoint-Convergence"
lean_digest: "sha256:e0ae01b25ae1e95a17df7d4f47deae91209fc3f9723127c9021404bf7295dd84"
---

<!-- generated:start -->
# Proof of Vigier's Monotone Convergence Theorem for Commuting Self-Adjoint Operators

The record of the Lean proof of [[Vigier-Monotone-Self-Adjoint-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_isSelfAdjoint_tendsto_of_monotone_commute`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Positive-Product-Of-Commuting-Positive]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Commute.eq`, `Commute.refl`, `Commute.sub_left`, `Commute.sub_right`, `Commute.symm`, `IsSelfAdjoint.sub`, `abs_sub_comm`, `add_apply`, `add_zero`, `le_abs_self`, `lt_of_pow_lt_pow_left₀`, `map_add`, `map_sub`, `mul_apply_eq_comp`, `mul_sub`, `neg_zero`, `sq`, `sq_nonneg`, `sq_pos_of_pos`, `sub_apply`, `sub_mul`, `sub_sub_cancel`, `zero_add`
- Mathlib.Analysis (9): `ContinuousLinearMap.IsPositive.re_inner_nonneg_left`, `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`, `ContinuousLinearMap.le_def`, `Filter.Tendsto.inner`, `dist_eq_norm`, `inner_add_left`, `inner_self_eq_norm_sq`, `inner_sub_left`, `norm_sub_rev`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (5): `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`, `le_total`, `lt_of_not_ge`
- Mathlib.Topology (9): `Filter.Tendsto.cauchySeq`, `Filter.Tendsto.sub`, `Metric.cauchySeq_iff`, `Real.dist_eq`, `cauchySeq_tendsto_of_complete`, `tendsto_atTop_ciInf`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 255 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
