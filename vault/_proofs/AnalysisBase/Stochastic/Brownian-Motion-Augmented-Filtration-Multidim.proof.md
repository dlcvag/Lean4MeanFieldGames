---
note: "Brownian-Motion-Augmented-Filtration-Multidim"
lean_digest: "sha256:ba8dddaf254acb820376f3e6651d4bd35d3d29d2e5e46d5a421cdbf419e1109b"
---

<!-- generated:start -->
# Proof of n-dimensional Brownian motion for the filtration with the null sets added

The record of the Lean proof of [[Brownian-Motion-Augmented-Filtration-Multidim]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.of_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltrationMultidim`
- `AnalysisBase.Stochastic.exists_isFilteredPreBrownianMotion_natural_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltrationMultidim`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.martingale_natural_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltrationMultidim`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.martingale_norm_sq_sub_natural_sup_null`, in `AnalysisBase.Stochastic.AugmentedFiltrationMultidim`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Filtered-Brownian-Motion-Multidim]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Multidimensional-Brownian-Motion-Natural-Filtration]]
- [[Multidimensional-Brownian-Motion-Martingale]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (18): `Measurable.mono`, `MeasurableSet.compl`, `MeasurableSet.empty`, `MeasurableSet.iUnion`, `MeasurableSpace.generateFrom_le`, `MeasurableSpace.measurableSet_generateFrom`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.mono`, `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`, `MeasureTheory.ae_eq_empty`, `MeasureTheory.condExp_of_not_integrable`, `MeasureTheory.integrable_condExp`, `MeasureTheory.measure_congr`, `MeasureTheory.setIntegral_condExp`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.stronglyMeasurable_condExp`
- Mathlib.Order (12): `Filter.EventuallyEq.refl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.compl`, `Filter.EventuallyEqSet.countable_iUnion`, `Filter.EventuallyEqSet.inter`, `Filter.EventuallyEqSet.rfl`, `le_rfl`, `le_sup_left`, `le_sup_right`, `sup_le`, `sup_le_sup_right`
- Mathlib.Probability (4): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `ProbabilityTheory.Indep_iff`

The proof also uses 109 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
