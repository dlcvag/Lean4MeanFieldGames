---
note: "Periodic-Viscosity-Comparison-Lipschitz-Supersolution"
lean_digest: "sha256:4fa395cfde975ab2f1ddd72805f108af3c1d2690ebaad31c906ffd7aaf1008dd"
---

<!-- generated:start -->
# Proof of Comparison for periodic viscosity solutions with a Lipschitz supersolution

The record of the Lean proof of [[Periodic-Viscosity-Comparison-Lipschitz-Supersolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right`, in `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_sub_comm`, `map_neg`, `neg_apply`, `neg_eq_zero`, `neg_le_neg`, `neg_le_neg_iff`, `neg_neg`, `neg_sub_neg`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`
- Mathlib.Analysis (6): `ContDiff.comp`, `ContDiff.neg`, `ContDiff.prodMk`, `contDiff_fst`, `contDiff_snd`, `fderiv_neg`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`
- Mathlib.Topology (3): `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.neg`

The proof also uses 199 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
