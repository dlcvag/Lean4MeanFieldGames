---
note: "Stationary-Fokker-Planck-Periodic-Lower-Bound"
lean_digest: "sha256:8a55cb00eef5f96171d8b6c1678a335c153e10bea03a74614fbbb57962d7a865"
---

<!-- generated:start -->
# Proof of Uniform positive lower bound for periodic stationary Fokker–Planck solutions

The record of the Lean proof of [[Stationary-Fokker-Planck-Periodic-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_viscosity`, in `PDEBase.FokkerPlanck.StationaryPositivity`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Stationary-Fokker-Planck-Positivity-Viscosity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Int.floor_le`, `Int.lt_floor_add_one`, `zero_le_one`
- Mathlib.Analysis (1): `ContDiff.continuous`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (7): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Order (3): `LE.le.trans_eq`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (6): `Continuous.continuousOn`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `isCompact_univ_pi`

The proof also uses 161 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
