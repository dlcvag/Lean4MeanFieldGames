---
note: "Transport-Constant-Homogeneous-Uniqueness"
lean_digest: "sha256:f66ac2f91ad9f1d18801cbc88d823fde68dfcf6a5f4a676694c172799de9667b"
---

<!-- generated:start -->
# Proof of Uniqueness for the homogeneous constant-coefficient transport equation

The record of the Lean proof of [[Transport-Constant-Homogeneous-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_homogeneous_unique`, in `PDEBase.FokkerPlanck.TransportConstant`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `add_comm`, `add_neg_cancel`, `add_zero`, `map_add`, `neg_eq_zero`, `neg_smul`, `one_ne_zero`, `one_smul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (17): `ContDiffAt.differentiableAt`, `ContDiffOn.continuousOn`, `ContDiffWithinAt.contDiffAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.prodMk`, `HasFDerivAt.unique`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (3): `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`
- Mathlib.Order (5): `Filter.mem_of_superset`, `LT.lt.le`, `eq_or_lt_of_le`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (10): `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.prodMk`, `ContinuousOn.comp`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id'`, `continuous_snd`, `isOpen_lt`

The proof also uses 209 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
