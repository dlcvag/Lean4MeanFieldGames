---
note: "Lagrangian-Perturbation-Convex-LSC-Right"
lean_digest: "sha256:49c60edda918f33b46aa0b70567ff695658830f28af876880ce6ef7742b5bdaa"
---

<!-- generated:start -->
# Proof of Slice convexity and lower semicontinuity of the Lagrangian perturbation

The record of the Lean proof of [[Lagrangian-Perturbation-Convex-LSC-Right]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Perturbation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_mul`, `map_add`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `convex_empty`
- Mathlib.Data (3): `EReal.coe_le_coe_iff`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (2): `iSup₂_le_iff`, `le_of_not_gt`
- Mathlib.Topology (6): `Continuous.add`, `Continuous.comp`, `Continuous.lowerSemicontinuous`, `continuous_coe_real_ereal`, `continuous_const`, `lowerSemicontinuous_biSup`

The proof also uses 174 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
