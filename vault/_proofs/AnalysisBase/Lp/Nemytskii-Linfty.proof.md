---
note: "Nemytskii-Linfty"
lean_digest: "sha256:b8a98aa3fa40b808ef4d83f430baa06ba515a3a7bbc1eceebf5b10227c5e875c"
---

<!-- generated:start -->
# Proof of Nemytskii operators map Linfty into Linfty

The record of the Lean proof of [[Nemytskii-Linfty]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_top_nemytskii`, in `AnalysisBase.Lp.NemytskiiTop`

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

- Mathlib.Algebra (6): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_le_add`, `le_abs_self`, `mul_le_mul_of_nonneg_right`
- Mathlib.Analysis (2): `Real.norm_eq_abs`, `norm_nonneg`
- Mathlib.MeasureTheory (14): `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.norm`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (4): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_refl`
- Mathlib.Topology (1): `Continuous.tendsto`

The proof also uses 92 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
