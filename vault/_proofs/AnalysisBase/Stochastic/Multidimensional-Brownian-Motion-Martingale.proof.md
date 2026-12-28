---
note: "Multidimensional-Brownian-Motion-Martingale"
lean_digest: "sha256:b6b5702abc399af0b1bcdf508e165fb8e2cb56dabbba74f9226a32577d145084"
---

<!-- generated:start -->
# Proof of n-dimensional Brownian motion and $|B_t|^2 - nt$ are martingales for its filtration

The record of the Lean proof of [[Multidimensional-Brownian-Motion-Martingale]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.martingale_natural`, in `AnalysisBase.Stochastic.BrownianMotionMartingale`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.martingale_norm_sq_sub_natural`, in `AnalysisBase.Stochastic.BrownianMotionMartingale`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Mean]]
- [[Multidimensional-Brownian-Motion-Natural-Filtration]]
- [[Brownian-Motion-Increment-Second-Moment]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Pi.add_apply`, `Pi.sub_apply`, `Pi.zero_apply`, `add_sub_cancel`, `add_zero`, `one_le_two`, `one_smul`, `sub_eq_zero`, `sub_self`
- Mathlib.Analysis (3): `inner_zero_right`, `norm_add_sq_real`, `real_inner_smul_left`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (28): `ContinuousLinearMap.memLp_of_bilin`, `Measurable.comap_le`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.sub`, `MeasureTheory.StronglyMeasurable.comp_measurable`, `MeasureTheory.StronglyMeasurable.const_smul`, `MeasureTheory.StronglyMeasurable.fun_pow`, `MeasureTheory.StronglyMeasurable.fun_sub`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.norm`, `MeasureTheory.StronglyMeasurable.pow`, `MeasureTheory.StronglyMeasurable.sub`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_bilin_of_stronglyMeasurable_left`, `MeasureTheory.condExp_of_stronglyMeasurable`, `MeasureTheory.condExp_sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.probReal_univ`, `MeasureTheory.stronglyMeasurable_const`, `comap_measurable`, `stronglyMeasurable_id`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Probability (3): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.condExp_indep_eq`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
