---
note: "Hamiltonian-Momentum-Derivative-Bijective"
lean_digest: "sha256:d5af366eadc5e1f03bb2bb766108aa98df5f9fca01f483ebb687d34ae55c5b39"
---

<!-- generated:start -->
# Proof of The momentum derivative of a superlinear Hamiltonian with positive second derivative is a bijection

The record of the Lean proof of [[Hamiltonian-Momentum-Derivative-Bijective]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strictMono_continuous_bijective_of_superlinear`, in `AnalysisBase.Convex.LegendreParameter`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_nonneg`, `abs_of_neg`, `abs_of_pos`, `div_le_div_of_nonneg_right`, `div_le_self`, `div_neg`, `le_abs_self`, `neg_abs_le`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_pos`, `sub_div`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (5): `DifferentiableAt.continuousAt`, `HasDerivAt.continuousAt`, `differentiableAt_of_deriv_ne_zero`, `exists_hasDerivAt_eq_slope`, `strictMono_of_deriv_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (20): `Filter.Eventually.exists`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.Tendsto.eventually_le_atBot`, `Filter.Tendsto.mono_left`, `Filter.tendsto_atBot_atBot`, `Filter.tendsto_atBot_atTop`, `Filter.tendsto_atTop_atTop`, `LT.lt.le`, `LT.lt.ne'`, `StrictMono.injective`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_sup_left`, `le_sup_right`, `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `min_le_left`, `min_le_right`
- Mathlib.Topology (4): `ContinuousAt.continuousWithinAt`, `cocompact_eq_atBot_atTop`, `continuous_iff_continuousAt`, `mem_range_of_exists_le_of_exists_ge`

The proof also uses 221 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
