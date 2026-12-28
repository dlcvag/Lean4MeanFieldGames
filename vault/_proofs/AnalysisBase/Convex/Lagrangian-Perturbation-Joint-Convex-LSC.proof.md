---
note: "Lagrangian-Perturbation-Joint-Convex-LSC"
lean_digest: "sha256:3d05db2ccbfa6b7f00798e7e5da27840822f76fdad8bf0f3416199e346d616ad"
---

<!-- generated:start -->
# Proof of Joint convexity and lower semicontinuity of the Lagrangian perturbation

The record of the Lean proof of [[Lagrangian-Perturbation-Joint-Convex-LSC]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Perturbation]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `map_add`, `mul_nonneg_of_nonpos_of_nonpos`
- Mathlib.Data (9): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `Nat.cast_zero`, `Set.eq_empty_or_nonempty`, `Set.ext`, `Set.mem_inter_iff`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (13): `LE.le.trans`, `Set.mem_iInter`, `iSup_bot`, `iSup_of_empty'`, `iSup₂_le_iff`, `le_iSup₂`, `le_iSup₂_of_le`, `le_of_not_gt`, `le_rfl`, `ne_bot_of_le_ne_bot`, `not_le_of_gt`, `sSup_empty`, `top_ne_bot`
- Mathlib.Topology (16): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousOn.lowerSemicontinuousOn`, `IsClosed.inter`, `IsClosed.prod`, `LowerSemicontinuous.isClosed_preimage`, `LowerSemicontinuousOn.add`, `LowerSemicontinuousOn.comp`, `continuous_fst`, `continuous_snd`, `isClosed_biInter`, `isClosed_empty`, `isClosed_induced_iff`, `isClosed_univ`, `lowerSemicontinuous_iff_isClosed_preimage`, `lowerSemicontinuous_restrict_iff`

The proof also uses 194 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
