---
note: "Brownian-Motion-Natural-Filtration"
lean_digest: "sha256:18ef43cf4761f207d953ab831f802e00f110c7cfeb94e01cdedd2041e01f1517"
---

<!-- generated:start -->
# Proof of Brownian motion for the filtration it generates

The record of the Lean proof of [[Brownian-Motion-Natural-Filtration]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isFilteredPreBrownianReal_natural`, in `AnalysisBase.Stochastic.FilteredBrownianMotion`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_tsub_cancel_of_le`
- Mathlib.MeasureTheory (4): `Measurable.comap_le`, `Measurable.comp`, `comap_measurable`, `measurable_pi_apply`
- Mathlib.Order (1): `Eq.le`
- Mathlib.Probability (6): `MeasureTheory.Filtration.natural_eq_comap`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.StronglyAdapted.adapted`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsPreBrownianReal.indepFun_shift`, `ProbabilityTheory.indep_of_indep_of_le`

The proof also uses 44 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
