---
note: "Stationary-Ergodic-HJB-Unique-Lambda"
lean_digest: "sha256:5440014f1583b21bfcd1b4834c6cf943bddbb089e4af8f2a32411bd49aebe412"
---

<!-- generated:start -->
# Proof of Uniqueness of the ergodic constant for stationary HJB equations

The record of the Lean proof of [[Stationary-Ergodic-HJB-Unique-Lambda]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda`, in `MFG.Uniqueness.StationaryValue`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_le_two`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (8): `ContDiff.clm_apply`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.sub`, `PiLp.ext`, `contDiff_const`, `fderiv_fun_sub`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (2): `le_antisymm`, `le_of_not_gt`
- Mathlib.Topology (1): `ContinuousLinearMap.sub_apply`

The proof also uses 197 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
