---
note: "Wiener-Algebra-Derivative-Estimate"
lean_digest: "sha256:826ba092061d75b66162c06a2dbb79e38a482a04c9581b1b6fe45e9c807fa75f"
---

<!-- generated:start -->
# Proof of Cauchy estimate for the derivative multiplier on the analytic Wiener scale

The record of the Lean proof of [[Wiener-Algebra-Derivative-Estimate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.wienerSummable_diffFourier`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.wienerNorm_diffFourier_le`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.realFourier_diffFourier`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

## Prerequisites

### Used in the statement

- [[Wiener-Algebra-Fourier-Operations]]
- [[Wiener-Algebra-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `abs_nonneg`, `abs_of_pos`, `add_zero`, `div_eq_mul_inv`, `div_one`, `inv_pos_of_pos`, `mul_inv_le_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `pow_one`, `star_mul'`, `sub_eq_zero_of_eq`, `sub_pos`
- Mathlib.Analysis (11): `Complex.norm_I`, `Complex.norm_intCast`, `Complex.norm_ofNat`, `Complex.norm_real`, `Real.add_one_le_exp`, `Real.exp_add`, `Real.exp_neg`, `Real.exp_pos`, `Real.pi_pos`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (2): `Complex.conj_I`, `Complex.conj_ofReal`
- Mathlib.Data (5): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `map_intCast`, `map_ofNat`
- Mathlib.Order (5): `LE.le.trans_eq'`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (4): `Summable.const_smul`, `Summable.of_nonneg_of_le`, `Summable.tsum_le_tsum`, `tsum_mul_left`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
