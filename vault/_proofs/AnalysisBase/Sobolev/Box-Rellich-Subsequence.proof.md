---
note: "Box-Rellich-Subsequence"
lean_digest: "sha256:48261474c02908311a18eb68720bb555c3ef820ae2ed6f4ade9da5c851d3877b"
---

<!-- generated:start -->
# Proof of Strongly convergent subsequences of $C^1$ functions on a box

The record of the Lean proof of [[Box-Rellich-Subsequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_rellich_subsequence`, in `AnalysisBase.Sobolev.BoxRellich`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Rellich-Totally-Bounded]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.mul_sum`, `Finset.sum_congr`, `inv_mul_cancel₀`, `inv_nonneg`, `mul_add`, `mul_inv_cancel₀`, `mul_le_mul'`, `one_ne_zero`, `one_smul`, `smul_apply`, `smul_smul`, `zero_lt_one`
- Mathlib.Analysis (4): `ContDiff.const_smul`, `ContDiff.differentiable`, `Real.enorm_eq_ofReal`, `fderiv_const_smul`
- Mathlib.Basic (3): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`
- Mathlib.MeasureTheory (3): `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.toLp_const_smul`, `MeasureTheory.eLpNorm_const_smul`
- Mathlib.Order (7): `Filter.Tendsto.congr`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_refl`, `lt_of_lt_of_le`
- Mathlib.Topology (6): `Filter.Tendsto.const_smul`, `IsCompact.tendsto_subseq`, `TotallyBounded.closure`, `TotallyBounded.isCompact_of_isClosed`, `isClosed_closure`, `subset_closure`

The proof also uses 174 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
