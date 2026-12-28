---
note: "Brownian-Riemann-Sums"
lean_digest: "sha256:e45cb2fb431b1e70187f07f27d4562e7dee0074b956ea3d0867b9b889007b108"
---

<!-- generated:start -->
# Proof of Riemann sums of Brownian motion at the left and right points

The record of the Lean proof of [[Brownian-Riemann-Sums]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic`, in `AnalysisBase.Stochastic.BrownianRiemannSums`
- `AnalysisBase.Stochastic.integral_sum_right_mul_inc_dyadic`, in `AnalysisBase.Stochastic.BrownianRiemannSums`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `CharP.cast_eq_zero`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_range_sub`, `div_le_div_of_nonneg_right`, `mul_sub`, `pow_pos`, `sub_self`, `sub_zero`, `zero_div`
- Mathlib.Data (1): `Nat.mono_cast`
- Mathlib.MeasureTheory (4): `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_sub`
- Mathlib.Order (6): `inf_of_le_left`, `le_of_lt`, `min_assoc`, `min_eq_left`, `min_eq_right`, `min_self`
- Mathlib.Probability (7): `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.covariance_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.covariance_eq_sub`

The proof also uses 106 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
