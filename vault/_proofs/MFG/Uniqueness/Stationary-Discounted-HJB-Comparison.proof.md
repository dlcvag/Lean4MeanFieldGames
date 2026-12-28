---
note: "Stationary-Discounted-HJB-Comparison"
lean_digest: "sha256:8f9a1b257d47e03eec00ecee3507e600d712ca75db3f74c6951f1d70922ee8e3"
---

<!-- generated:start -->
# Proof of Comparison principle for stationary discounted HJB equations

The record of the Lean proof of [[Stationary-Discounted-HJB-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_discounted_hjb_comparison`, in `MFG.Uniqueness.StationaryValue`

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

- Mathlib.Algebra (7): `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_nonneg_of_nonpos_of_nonpos`, `nonpos_of_mul_nonpos_right`, `one_le_two`, `one_ne_zero`, `sub_eq_zero`
- Mathlib.Analysis (8): `ContDiff.clm_apply`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.sub`, `PiLp.ext`, `contDiff_const`, `fderiv_fun_sub`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (2): `LE.le.trans`, `le_of_not_gt`
- Mathlib.Topology (1): `ContinuousLinearMap.sub_apply`

The proof also uses 199 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
