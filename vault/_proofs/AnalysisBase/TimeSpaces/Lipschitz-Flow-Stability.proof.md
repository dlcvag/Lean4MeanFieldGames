---
note: "Lipschitz-Flow-Stability"
lean_digest: "sha256:34181d4a4e20bcb196318c94a819281dbc707e2e2a6ce5698eb9e67eb9ebd89b"
---

<!-- generated:start -->
# Proof of Exponential stability of globally Lipschitz ODE flows

The record of the Lean proof of [[Lipschitz-Flow-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.lipschitz_flow_stability`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `mul_comm`, `sub_zero`
- Mathlib.Analysis (4): `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.mono`, `dist_eq_norm`, `dist_le_of_trajectories_ODE`
- Mathlib.Order (4): `Set.Icc_subset_Ici_self`, `Set.Ici_subset_Ici`, `le_refl`, `le_rfl`
- Mathlib.Topology (1): `ContinuousOn.mono`

The proof also uses 53 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
