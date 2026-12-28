---
note: "Positive-Product-Of-Commuting-Positive"
lean_digest: "sha256:99cfdc923cea6b158b6e90966d4c3879bd8f174d77d8e00599a55062e108dc6c"
---

<!-- generated:start -->
# Proof of Positivity of the Product of Commuting Positive Operators

The record of the Lean proof of [[Positive-Product-Of-Commuting-Positive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isPositive_mul_of_commute`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Positive-Operator-Series-Of-Squares]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Algebra.algebraMap_eq_smul_one`, `Commute.add_right`, `Commute.eq`, `Commute.one_right`, `Commute.pow_right`, `Commute.smul_right`, `Commute.symm`, `Finset.sum_nonneg`, `IsSelfAdjoint.add`, `IsSelfAdjoint.commute_iff`, `IsSelfAdjoint.eq_1`, `IsSelfAdjoint.pow`, `IsSelfAdjoint.star_eq`, `Polynomial.aeval_C`, `Polynomial.aeval_X`, `Polynomial.induction_on`, `Polynomial.map_C`, `Polynomial.map_X`, `Polynomial.map_add`, `Polynomial.map_mul`, `Polynomial.map_pow`, `map_add`, `map_mul`, `map_pow`, `map_sum`, `mul_apply_eq_comp`, `mul_assoc`, `one_mul`, `smul_mul_assoc`, `sq`, `star_one`
- Mathlib.Analysis (11): `Continuous.inner`, `ContinuousLinearMap.IsPositive.isSelfAdjoint`, `ContinuousLinearMap.IsPositive.re_inner_nonneg_left`, `ContinuousLinearMap.isPositive_def'`, `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`, `ContinuousLinearMap.reApplyInnerSelf_apply`, `RCLike.algebraMap_eq_ofReal`, `RCLike.conj_ofReal`, `RCLike.continuous_re`, `RCLike.star_def`, `sum_inner`
- Mathlib.Order (1): `Filter.Tendsto.comp`
- Mathlib.Topology (4): `Continuous.comp`, `Continuous.tendsto`, `continuous_const`, `ge_of_tendsto'`

The proof also uses 133 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
