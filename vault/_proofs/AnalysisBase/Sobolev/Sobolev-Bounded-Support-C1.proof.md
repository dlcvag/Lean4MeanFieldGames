---
note: "Sobolev-Bounded-Support-C1"
lean_digest: "sha256:8fd0cd177bf119dbbc104cc458ea5653448c95f0af97e051a704ff580d40c46f"
---

<!-- generated:start -->
# Proof of Sobolev inequality for $C^1$ functions compactly supported in a bounded open set

The record of the Lean proof of [[Sobolev-Bounded-Support-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.sobolev_bounded_support_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gagliardo-Nirenberg-Sobolev-C1]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Function.mem_support`, `Right.add_pos_of_nonneg_of_pos`, `div_one`, `mul_le_mul'`, `mul_nonneg`, `mul_one`, `mul_right_comm`, `neg_neg_of_pos`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `sub_nonneg`, `sub_pos_of_lt`, `tsub_pos_of_lt`, `zero_lt_one`
- Mathlib.Analysis (5): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ENNReal.ofReal_rpow_of_nonneg`, `Real.rpow_nonneg`, `fderiv_of_notMem_tsupport`
- Mathlib.Basic (18): `ENNReal.coe_div`, `ENNReal.coe_lt_coe`, `ENNReal.coe_mul`, `ENNReal.coe_natCast`, `ENNReal.coe_ne_top`, `ENNReal.coe_sub`, `ENNReal.coe_toNNReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_div`, `NNReal.coe_mul`, `NNReal.coe_natCast`, `NNReal.coe_sub`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`
- Mathlib.Order (14): `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.ne_top`, `LT.lt.trans`, `LT.lt.trans_le`, `Ne.lt_top`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`
- Mathlib.Topology (1): `subset_tsupport`

The proof also uses 294 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
