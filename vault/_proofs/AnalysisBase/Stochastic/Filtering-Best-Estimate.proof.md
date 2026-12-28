---
note: "Filtering-Best-Estimate"
lean_digest: "sha256:493b142a21d2d654865663db9661887b5eeba6ca0bc8c2214c1bf7412a9bc437"
---

<!-- generated:start -->
# Proof of The best estimate is the conditional expectation

The record of the Lean proof of [[Filtering-Best-Estimate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.condExp_meanSquareError_le`, in `AnalysisBase.Stochastic.ConditionalExpectationProjection`
- `AnalysisBase.Stochastic.ae_eq_condExp_of_meanSquareError_le`, in `AnalysisBase.Stochastic.ConditionalExpectationProjection`
- `AnalysisBase.Stochastic.starProjection_lpMeas_ae_eq_condExp_euclidean`, in `AnalysisBase.Stochastic.ConditionalExpectationProjection`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Pi.sub_apply`, `Submodule.sub_mem`, `add_zero`, `le_add_of_nonneg_right`, `neg_zero`, `pow_eq_zero_iff`, `sq`, `sq_nonneg`, `sub_eq_zero`, `two_ne_zero`, `zero_add`
- Mathlib.Analysis (5): `Submodule.starProjection_apply_mem`, `Submodule.starProjection_inner_eq_zero`, `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero`, `norm_eq_zero`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (12): `Measurable.stronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.condExp`, `MeasureTheory.MemLp.condExpL2_ae_eq_condExp`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable`, `MeasureTheory.stronglyMeasurable_condExp`
- Mathlib.Order (5): `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_antisymm`, `le_of_not_gt`

The proof also uses 226 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
