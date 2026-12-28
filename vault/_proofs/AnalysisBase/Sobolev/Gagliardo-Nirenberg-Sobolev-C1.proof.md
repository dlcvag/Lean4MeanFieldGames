---
note: "Gagliardo-Nirenberg-Sobolev-C1"
lean_digest: "sha256:29e8de3cab7dbaabf9bd0111521923bcfd11f30163bc079a171ab644d9d9ce4e"
---

<!-- generated:start -->
# Proof of Gagliardo–Nirenberg–Sobolev inequality for compactly supported $C^1$ functions

The record of the Lean proof of [[Gagliardo-Nirenberg-Sobolev-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Right.add_pos_of_nonneg_of_pos`, `div_one`, `le_self_add`, `mul_le_mul'`, `mul_one`, `one_mul`, `one_ne_zero`, `sub_pos_of_lt`, `tsub_pos_of_lt`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (2): `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, `finrank_euclideanSpace_fin`
- Mathlib.Basic (14): `ENNReal.coe_div`, `ENNReal.coe_lt_coe`, `ENNReal.coe_mul`, `ENNReal.coe_natCast`, `ENNReal.coe_sub`, `ENNReal.coe_toNNReal`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_div`, `NNReal.coe_mul`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `NNReal.coe_sub`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.Order (9): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.ne_top`, `LT.lt.trans`, `LT.lt.trans_le`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`

The proof also uses 203 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
