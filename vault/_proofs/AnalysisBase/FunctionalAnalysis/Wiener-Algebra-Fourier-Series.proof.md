---
note: "Wiener-Algebra-Fourier-Series"
lean_digest: "sha256:4f77754efc934e724ce9ba3fcda9848f0914d4261358d63988d63896bc69aa35"
---

<!-- generated:start -->
# Proof of Fourier series of analytic Wiener sequences

The record of the Lean proof of [[Wiener-Algebra-Fourier-Series]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.evalFourier_periodic`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.evalFourier_real`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.evalFourier_conv`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.evalFourier_expWiener`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.hasDerivAt_evalFourier`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

## Prerequisites

### Used in the statement

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Wiener-Algebra-Convolution-Bound]]
- [[Wiener-Algebra-Derivative-Estimate]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Complex.conj_conj`, `Equiv.neg_apply`, `Finset.mul_sum`, `Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_product`, `abs_nonneg`, `abs_zero`, `add_sub_cancel`, `add_sub_cancel_left`, `div_eq_mul_inv`, `div_nonneg`, `inv_pos_of_pos`, `ite_mul`, `map_mul`, `map_neg`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_left_comm`, `mul_mul_mul_comm`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `one_mul`, `pow_nonneg`, `pow_succ'`, `pow_zero`
- Mathlib.Analysis (28): `Complex.conj_tsum`, `Complex.exp_add`, `Complex.exp_conj`, `Complex.exp_eq_exp_ℂ`, `Complex.exp_int_mul_two_pi_mul_I`, `Complex.exp_zero`, `Complex.norm_exp_ofReal_mul_I`, `Complex.norm_natCast`, `ContinuousLinearMap.hasDerivAt`, `HasDerivAt.cexp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `NormedSpace.exp_eq_tsum_div`, `Real.exp_eq_exp_ℝ`, `Real.exp_pos`, `Real.exp_zero`, `Real.one_le_exp`, `Real.summable_pow_div_factorial`, `Summable.mul_of_nonneg`, `Summable.norm`, `Summable.of_norm`, `Summable.of_norm_bounded`, `hasDerivAt_tsum_of_isPreconnected`, `norm_inv`, `norm_mul`, `norm_nonneg`, `norm_zero`, `tsum_mul_tsum_of_summable_norm`
- Mathlib.Basic (6): `Complex.conj_I`, `Complex.conj_eq_iff_im`, `Complex.conj_ofReal`, `Complex.ofReal_add`, `Complex.ofReal_mul`, `Iff.not`
- Mathlib.Data (14): `Finset.mem_image_of_mem`, `Finset.mem_product`, `Finset.mem_singleton`, `Int.cast_neg`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Nat.factorial_pos`, `Set.mem_univ`, `map_intCast`, `map_ofNat`
- Mathlib.Order (8): `Eq.le`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`
- Mathlib.Topology (14): `Equiv.summable_iff`, `Equiv.tsum_eq`, `Summable.of_nonneg_of_le`, `Summable.sum_le_tsum`, `Summable.tsum_le_of_sum_le`, `Summable.tsum_sigma`, `isOpen_univ`, `summable_of_ne_finset_zero`, `summable_of_sum_le`, `tsum_congr`, `tsum_eq_single`, `tsum_mul_left`, `tsum_mul_right`, `tsum_nonneg`

The proof also uses 325 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
