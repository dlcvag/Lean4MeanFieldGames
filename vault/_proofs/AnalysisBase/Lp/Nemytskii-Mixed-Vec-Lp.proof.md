---
note: "Nemytskii-Mixed-Vec-Lp"
lean_digest: "sha256:61cf9d6351ae69cdaf0a4f9f5da2f92d03398be04178d7aa02e2b26bdac7e156"
---

<!-- generated:start -->
# Proof of Vector-valued two-exponent Nemytskii operator maps $L^{as} \times L^{bs}$ into $L^s$

The record of the Lean proof of [[Nemytskii-Mixed-Vec-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_nemytskii_mixed_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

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

- Mathlib.Algebra (11): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_nonneg`, `le_abs_self`, `mul_comm`, `mul_le_mul_of_nonneg_left`
- Mathlib.Analysis (2): `Real.rpow_nonneg`, `norm_nonneg`
- Mathlib.Basic (4): `ENNReal.mul_div_cancel_right`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.MeasureTheory (16): `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.MemLp.abs`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (6): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`
- Mathlib.Topology (1): `Continuous.tendsto`

The proof also uses 123 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
