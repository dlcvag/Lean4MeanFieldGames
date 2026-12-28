---
note: "Bishop-Phelps-Conical-Maximal"
lean_digest: "sha256:c6d86d6e7b4dc4a0fc225e475365362a51e43beee325c6629af83bcff4315aed"
---

<!-- generated:start -->
# Proof of Maximal element for the Bishop–Phelps conical ordering

The record of the Lean proof of [[Bishop-Phelps-Conical-Maximal]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_cone_maximal`, in `AnalysisBase.Convex.EkelandTemamComplements`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Ekeland-Variational-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `abs_of_nonneg`, `mul_le_mul_of_nonneg_right`, `mul_max_of_nonneg`, `mul_nonneg`, `one_mul`
- Mathlib.Analysis (2): `dist_eq_norm`, `norm_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`, `lt_min`, `max_le`, `min_le_left`, `min_le_right`
- Mathlib.Topology (7): `Continuous.comp`, `Continuous.lowerSemicontinuous`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_snd`, `continuous_subtype_val`, `dist_comm`

The proof also uses 159 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
