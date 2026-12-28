---
note: "Transport-Constant-Nonhomogeneous-Uniqueness"
lean_digest: "sha256:22ef198cdb97eed5d27e7d6d0f4fcff503c93712b7824602bad5ea0a4c8fc2bb"
---

<!-- generated:start -->
# Proof of Uniqueness for the nonhomogeneous constant-coefficient transport equation

The record of the Lean proof of [[Transport-Constant-Nonhomogeneous-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_nonhomogeneous_unique`, in `PDEBase.FokkerPlanck.TransportConstant`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_comm`, `add_neg_cancel`, `add_sub_cancel_right`, `add_zero`, `map_add`, `neg_add_cancel`, `neg_eq_zero`, `neg_smul`, `one_ne_zero`, `one_smul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (17): `ContDiffAt.differentiableAt`, `ContDiffOn.continuousOn`, `ContDiffWithinAt.contDiffAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.prodMk`, `HasFDerivAt.unique`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (4): `ContinuousOn.intervalIntegrable`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_same`
- Mathlib.Order (6): `Filter.mem_of_superset`, `LT.lt.le`, `Set.uIcc_of_le`, `eq_or_lt_of_le`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (10): `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.prodMk`, `ContinuousOn.comp`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id'`, `continuous_snd`, `isOpen_lt`

The proof also uses 212 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
