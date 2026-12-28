---
note: "Nemytskii-Lp"
lean_digest: "sha256:2f592b9f3ce8f6caf850a634202bca2302c9b36c0ec236916f50be690e4cb89c"
---

<!-- generated:start -->
# Proof of Nemytskii operators map Lr into Ls

The record of the Lean proof of [[Nemytskii-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_nemytskii`, in `AnalysisBase.Lp.Nemytskii`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_le_add`, `div_div_cancel₀`, `div_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_right`, `zero_lt_one`
- Mathlib.Analysis (3): `Real.norm_eq_abs`, `Real.rpow_nonneg`, `norm_nonneg`
- Mathlib.Basic (2): `ENNReal.ofReal_div_of_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.MeasureTheory (14): `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (8): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.trans_le`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`
- Mathlib.Topology (1): `Continuous.tendsto`

The proof also uses 128 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
