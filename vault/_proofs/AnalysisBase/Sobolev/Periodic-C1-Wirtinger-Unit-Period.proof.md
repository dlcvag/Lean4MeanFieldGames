---
note: "Periodic-C1-Wirtinger-Unit-Period"
lean_digest: "sha256:18b8d2d1ab0981d3a2d46b15ce17fac628db7034985080ff26a633aee95beae9"
---

<!-- generated:start -->
# Proof of Sharp Wirtinger inequality for C¹ periodic functions of period one

The record of the Lean proof of [[Periodic-C1-Wirtinger-Unit-Period]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.wirtinger_unit_period`, in `AnalysisBase.Sobolev.PeriodicC1Wirtinger`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Int.one_le_abs`, `abs_of_pos`, `div_neg`, `div_one`, `inv_one`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pow`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (21): `AddCircle.toCircle_zero`, `Complex.continuous_ofReal`, `Complex.norm_I`, `Complex.norm_intCast`, `Complex.norm_mul`, `Complex.norm_ofNat`, `Complex.norm_real`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `DifferentiableAt.hasDerivAt`, `HasDerivAt.ofReal_comp`, `IsCompact.exists_bound_of_continuousOn`, `Real.pi_ne_zero`, `Real.pi_pos`, `fourierCoeffOn_eq_integral`, `fourierCoeffOn_of_hasDerivAt`, `fourier_zero`, `hasSum_sq_fourierCoeffOn`, `norm_mul`, `norm_zero`
- Mathlib.Basic (1): `Complex.ofReal_ne_zero`
- Mathlib.Data (4): `Int.cast_ne_zero`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (6): `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `intervalIntegral.integral_ofReal`, `measurableSet_Ioc`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (4): `Continuous.comp`, `Continuous.continuousOn`, `HasSum.mul_left`, `hasSum_le`

The proof also uses 382 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
