---
note: "Quasi-Fejer-Summability"
lean_digest: "sha256:c8fd71aaaa11374f14cead5e6a03d02dc5e3d2101318ce3904408414f8d1d6b5"
---

<!-- generated:start -->
# Proof of Quasi-Fejer sequences: convergence and summability

The record of the Lean proof of [[Quasi-Fejer-Summability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently`, in `AnalysisBase.FunctionalAnalysis.QuasiFejer`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_range_succ`, `abs_le`, `abs_sub_comm`, `add_nonneg`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (7): `Filter.eventually_atTop`, `Filter.not_frequently`, `LT.lt.le`, `LT.lt.ne'`, `antitone_nat_of_succ_le`, `le_of_not_gt`, `not_lt`
- Mathlib.Topology (10): `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.bddAbove_range`, `HasSum.tendsto_sum_nat`, `Summable.hasSum`, `Summable.mul_right`, `Summable.of_nonneg_of_le`, `summable_nat_add_iff`, `summable_of_sum_range_le`, `tendsto_atTop_ciInf`

The proof also uses 180 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
