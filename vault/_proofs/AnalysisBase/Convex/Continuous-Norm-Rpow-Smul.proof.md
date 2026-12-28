---
note: "Continuous-Norm-Rpow-Smul"
lean_digest: "sha256:e2095bf3650dbde04a3f977d8fc0a6a13fb1974bdfa3241a8aa0a6deb7e8ee18"
---

<!-- generated:start -->
# Proof of Continuity of the gamma-power map

The record of the Lean proof of [[Continuous-Norm-Rpow-Smul]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuous_norm_rpow_smul`, in `AnalysisBase.Convex.GammaPower`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Norm-Norm-Rpow-Smul]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `smul_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (6): `ContinuousAt.norm`, `ContinuousAt.rpow_const`, `Real.zero_rpow`, `norm_ne_zero_iff`, `norm_zero`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `le_of_not_gt`
- Mathlib.Topology (4): `ContinuousAt.smul`, `ContinuousAt.tendsto`, `continuousAt_id`, `continuous_iff_continuousAt`

The proof also uses 109 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
