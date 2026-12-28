---
note: "Hopf-Lax-Value-Function"
lean_digest: "sha256:841928be60bf419426d966ec15d50c94d692053078edfeabaa977c7eff79886e"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula is the variational value function

The record of the Lean proof of [[Hopf-Lax-Value-Function]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_value_function`, in `PDEBase.HamiltonJacobi.HopfLaxValue`

## Prerequisites

### Used in the statement

- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Hopf-Lax-Minimizer-Exists]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_sub_cancel`, `add_zero`, `div_self`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `one_div`, `one_mul`, `one_smul`, `smul_eq_mul`, `sub_pos`, `sub_zero`, `zero_add`, `zero_div`, `zero_smul`
- Mathlib.Analysis (17): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.div_const`, `ContDiff.smul`, `ContDiffOn.continuousOn`, `ContDiffOn.derivWithin`, `ConvexOn.continuousOn`, `ConvexOn.map_set_average_le`, `HasDerivAt.const_add`, `HasDerivAt.div_const`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivWithinAt.derivWithin`, `contDiff_const`, `contDiff_id`, `hasDerivAt_id`, `uniqueDiffOn_Icc`
- Mathlib.Basic (3): `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (8): `ContinuousOn.intervalIntegrable_of_Icc`, `MeasureTheory.setAverage_eq`, `Real.volume_Ioc`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc`, `intervalIntegral.integral_of_le`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `IsLeast.csInf_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.uIcc_of_le`, `le_of_not_gt`
- Mathlib.Topology (4): `Continuous.comp_continuousOn`, `continuousOn_univ`, `isClosed_univ`, `isOpen_univ`

The proof also uses 262 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
