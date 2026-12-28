---
note: "Wiener-Algebra-Exponential-Bound"
lean_digest: "sha256:ad55a03a0d8d5463420d4f0355e7b32c156765be672d7318e14ee8cffe4c4e06"
---

<!-- generated:start -->
# Proof of Exponential series in the analytic Wiener algebra

The record of the Lean proof of [[Wiener-Algebra-Exponential-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.wienerSummable_expWiener`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.realFourier_expWiener`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.realFourier_convFourier`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

## Prerequisites

### Used in the statement

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Wiener-Algebra-Convolution-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Equiv.neg_apply`, `Finset.mul_sum`, `Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_product`, `MonoidWithZeroHom.map_ite_one_zero`, `abs_nonneg`, `abs_zero`, `div_eq_mul_inv`, `div_nonneg`, `inv_pos_of_pos`, `le_mul_of_one_le_right`, `map_inv₀`, `map_mul`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `pow_nonneg`, `pow_succ'`, `pow_zero`
- Mathlib.Analysis (15): `Complex.conj_tsum`, `Complex.norm_natCast`, `NormedSpace.exp_eq_tsum_div`, `Real.exp_eq_exp_ℝ`, `Real.exp_pos`, `Real.exp_zero`, `Real.one_le_exp`, `Real.summable_pow_div_factorial`, `Summable.norm`, `Summable.of_norm_bounded_eventually`, `norm_inv`, `norm_mul`, `norm_nonneg`, `norm_tsum_le_tsum_norm`, `norm_zero`
- Mathlib.Basic (2): `Complex.star_def`, `Iff.not`
- Mathlib.Data (8): `Finset.mem_image_of_mem`, `Finset.mem_product`, `Finset.mem_singleton`, `Int.cast_zero`, `Nat.cast_nonneg`, `Nat.cast_pos'`, `Nat.factorial_pos`, `map_natCast`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `le_of_lt`
- Mathlib.Topology (15): `Equiv.summable_iff`, `Equiv.tsum_eq`, `Summable.of_nonneg_of_le`, `Summable.sigma`, `Summable.sigma_factor`, `Summable.sum_le_tsum`, `Summable.tsum_le_of_sum_le`, `Summable.tsum_le_tsum`, `Summable.tsum_sigma`, `summable_of_ne_finset_zero`, `summable_of_sum_le`, `tsum_congr`, `tsum_eq_single`, `tsum_mul_right`, `tsum_nonneg`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
