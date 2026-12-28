---
note: "Controlled-ODE-Trajectory-Estimates"
lean_digest: "sha256:56d8aad6d18031993a67d3b04f5733fce10e30efc0cbb72ae792681170e1dcd6"
---

<!-- generated:start -->
# Proof of Lipschitz estimates for trajectories of a controlled ODE

The record of the Lean proof of [[Controlled-ODE-Trajectory-Estimates]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.controlledODE_lipschitz_time`, in `PDEBase.Control.ControlledODE`
- `PDEBase.Control.controlledODE_gronwall_initial`, in `PDEBase.Control.ControlledODE`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gronwall-Integral-Form]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Right.add_pos_of_nonneg_of_pos`, `add_le_add_right`, `add_sub_add_left_eq_sub`, `div_lt_iff₀`, `div_pos`, `eq_sub_of_add_eq'`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `neg_zero`, `sub_zero`, `zero_add`
- Mathlib.Analysis (3): `ContinuousOn.norm`, `dist_eq_norm`, `norm_add_le`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (12): `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (6): `LE.le.trans`, `LT.lt.le`, `Set.uIcc_subset_Icc`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (4): `ContinuousOn.mono`, `ContinuousOn.sub`, `Metric.continuousOn_iff`, `Real.dist_eq`

The proof also uses 205 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
