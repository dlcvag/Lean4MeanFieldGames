---
note: "Filtered-Brownian-Motion-Martingale"
lean_digest: "sha256:12f22fd778d335f4e0b37334a257fa215f7a67e720aa8fd87e0388a77a64fa34"
---

<!-- generated:start -->
# Proof of Brownian motion and its square minus time are martingales

The record of the Lean proof of [[Filtered-Brownian-Motion-Martingale]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.martingale`, in `AnalysisBase.Stochastic.FilteredBrownianMotion`
- `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.martingale_sq_sub`, in `AnalysisBase.Stochastic.FilteredBrownianMotion`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Pi.add_apply`, `Pi.mul_apply`, `Pi.sub_apply`, `Pi.zero_apply`, `abs_of_nonneg`, `add_zero`, `one_le_two`, `one_smul`, `sub_eq_zero`, `sub_nonneg`, `sub_self`, `sub_zero`
- Mathlib.MeasureTheory (24): `Measurable.comap_le`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.pow_const`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.sub`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_mul_of_stronglyMeasurable_left`, `MeasureTheory.condExp_of_stronglyMeasurable`, `MeasureTheory.condExp_sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_sub`, `MeasureTheory.probReal_univ`, `comap_measurable`, `measurable_id`, `measurable_id'`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Probability (16): `MeasureTheory.Adapted.measurable`, `MeasureTheory.Adapted.stronglyAdapted`, `MeasureTheory.Filtration.le`, `MeasureTheory.condExp_indep_eq`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (2): `Real.dist_eq`, `coe_nndist`

The proof also uses 190 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
