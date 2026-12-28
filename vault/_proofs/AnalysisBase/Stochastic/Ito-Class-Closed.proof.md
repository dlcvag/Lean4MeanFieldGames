---
note: "Ito-Class-Closed"
lean_digest: "sha256:ad3da70ee7af8c457ef8b612de56d5739418584261c7b3b70fb1f45a4a82d68b"
---

<!-- generated:start -->
# Proof of V(S, T) is closed and contains the elementary processes

The record of the Lean proof of [[Ito-Class-Closed]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isClosed_itoClass`, in `AnalysisBase.Stochastic.ItoClass`
- `AnalysisBase.Stochastic.elementaryClosure_le_itoClass`, in `AnalysisBase.Stochastic.ItoClass`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Elementary-Processes]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Set.indicator_of_notMem`
- Mathlib.LinearAlgebra (2): `Finsupp.range_linearCombination`, `Submodule.span_le`
- Mathlib.MeasureTheory (17): `Measurable.comp`, `Measurable.const_mul`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `Measurable.stronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.StronglyMeasurable.limUnder`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`, `measurableSet_Ico`, `measurable_const`, `measurable_fst`, `measurable_one`, `measurable_snd`
- Mathlib.Order (4): `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`
- Mathlib.Probability (2): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`
- Mathlib.Topology (3): `Filter.Tendsto.limUnder_eq`, `IsSeqClosed.isClosed`, `Submodule.topologicalClosure_minimal`

The proof also uses 150 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
