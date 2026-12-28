---
note: "Set-Integral-Tendsto-Zero-Of-Set-Limit-Null"
lean_digest: "sha256:c28dfd8f7ebd5d22a4a09a6d7b882d31637789bedd35e9222863297ec9663c3b"
---

<!-- generated:start -->
# Proof of Vanishing of Set Integrals Along Sets Converging to a Null Set

The record of the Lean proof of [[Set-Integral-Tendsto-Zero-Of-Set-Limit-Null]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero`, in `AnalysisBase.Lp.MeasureComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[Measure-Continuity-Set-Limit]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_le`
- Mathlib.Analysis (1): `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Basic (1): `ENNReal.zero_ne_top`
- Mathlib.Data (1): `Set.subset_univ`
- Mathlib.MeasureTheory (8): `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasurableSet.univ`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.measure_mono`, `MeasureTheory.setLIntegral_measure_zero`, `MeasureTheory.setLIntegral_univ`, `MeasureTheory.withDensity_apply`
- Mathlib.Order (3): `Filter.Tendsto.comp`, `Filter.limsup_eq_iInf_iSup_of_nat`, `LE.le.trans_lt`
- Mathlib.Topology (3): `ENNReal.tendsto_toReal`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 45 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
