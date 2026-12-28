---
note: "Wiener-Algebra-Convolution-Bound"
lean_digest: "sha256:29fe70168814d97b6940fccaef84a4bbc69a6fdd0729f4cd65d5def97ad2e933"
---

<!-- generated:start -->
# Proof of Convolution estimate in the analytic Wiener algebras on the circle

The record of the Lean proof of [[Wiener-Algebra-Convolution-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.wienerSummable_conv`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.wienerNorm_conv_le`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.wienerSummable_mono`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.wienerNorm_mono`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`
- `AnalysisBase.FunctionalAnalysis.wienerNorm_add_le`, in `AnalysisBase.FunctionalAnalysis.WienerAlgebra`

## Prerequisites

### Used in the statement

- [[Wiener-Algebra-Convolution]]
- [[Wiener-Algebra-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_add_le`, `abs_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `le_mul_of_one_le_right`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`
- Mathlib.Analysis (13): `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.norm_of_nonneg`, `Real.one_le_exp_iff`, `Summable.mul_of_nonneg`, `Summable.norm`, `Summable.of_norm_bounded_eventually`, `norm_add_le`, `norm_mul`, `norm_nonneg`, `norm_tsum_le_tsum_norm`, `tsum_mul_tsum_of_summable_norm`
- Mathlib.Data (2): `Int.cast_sub`, `Nat.cast_zero`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Topology (11): `Equiv.summable_iff`, `Equiv.tsum_eq`, `Summable.add`, `Summable.mul_right`, `Summable.of_nonneg_of_le`, `Summable.prod_factor`, `Summable.sigma`, `Summable.tsum_add`, `Summable.tsum_le_tsum`, `Summable.tsum_sigma`, `tsum_mul_right`

The proof also uses 176 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
