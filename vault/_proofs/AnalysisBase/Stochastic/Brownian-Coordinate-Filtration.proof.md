---
note: "Brownian-Coordinate-Filtration"
lean_digest: "sha256:58996ab50ebe79861274830bc5a3f0b17d28dbcec2030852317734312d50b659"
---

<!-- generated:start -->
# Proof of A coordinate of Brownian motion is a Brownian motion for the filtration of the whole motion

The record of the Lean proof of [[Brownian-Coordinate-Filtration]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.isFilteredPreBrownianReal_coord`, in `AnalysisBase.Stochastic.ItoExtensions`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.martingale_coord`, in `AnalysisBase.Stochastic.ItoExtensions`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Filtered-Brownian-Motion-Martingale]]
- [[Multidimensional-Brownian-Motion-Natural-Filtration]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `sub_add_cancel`, `sub_sub_sub_cancel_right`
- Mathlib.MeasureTheory (6): `Continuous.measurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.sub_const`, `MeasureTheory.StronglyMeasurable.measurable`, `comap_measurable`
- Mathlib.Probability (6): `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.Martingale.add`, `MeasureTheory.martingale_const`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`

The proof also uses 82 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
