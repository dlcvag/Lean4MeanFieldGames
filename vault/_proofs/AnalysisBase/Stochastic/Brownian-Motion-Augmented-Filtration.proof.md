---
note: "Brownian-Motion-Augmented-Filtration"
lean_digest: "sha256:9541ecd2384f89b998d423051479c082ea593f5693b497c2e6d65b100ec1b517"
---

<!-- generated:start -->
# Proof of Brownian motion for the filtration with the null sets added

The record of the Lean proof of [[Brownian-Motion-Augmented-Filtration]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.of_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltration`
- `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal_natural_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltration`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Brownian-Motion-Natural-Filtration]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (8): `Measurable.mono`, `MeasurableSet.compl`, `MeasurableSet.empty`, `MeasurableSet.iUnion`, `MeasurableSpace.generateFrom_le`, `MeasurableSpace.measurableSet_generateFrom`, `MeasureTheory.ae_eq_empty`, `MeasureTheory.measure_congr`
- Mathlib.Order (9): `Filter.EventuallyEqSet.compl`, `Filter.EventuallyEqSet.countable_iUnion`, `Filter.EventuallyEqSet.inter`, `Filter.EventuallyEqSet.rfl`, `le_rfl`, `le_sup_left`, `le_sup_right`, `sup_le`, `sup_le_sup_right`
- Mathlib.Probability (3): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.Indep_iff`

The proof also uses 50 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
