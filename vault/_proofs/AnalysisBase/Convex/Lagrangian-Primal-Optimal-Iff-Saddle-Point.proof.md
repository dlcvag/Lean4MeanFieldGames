---
note: "Lagrangian-Primal-Optimal-Iff-Saddle-Point"
lean_digest: "sha256:2894b890614d8aeed4f904a711d91ab3954c1eeac2e50b01ace07dbf1b85e21b"
---

<!-- generated:start -->
# Proof of Primal optimality via Lagrangian saddle points under stability

The record of the Lean proof of [[Lagrangian-Primal-Optimal-Iff-Saddle-Point]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable`, in `AnalysisBase.Convex.Lagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Of-Perturbed-Problem]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]
- [[Fenchel-Conjugate]]

## Theorems used in the proof

- [[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_zero`, `map_zero`, `neg_neg`, `sub_zero`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (11): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.coe_zero`, `EReal.neg_le_neg_iff`, `EReal.sub_top`, `Nat.cast_zero`
- Mathlib.Order (11): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.trans_le`, `bot_le`, `iInf_le`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_iSup`, `le_of_not_gt`
- Mathlib.Topology (11): `Continuous.add`, `Continuous.continuousAt`, `Continuous.lowerSemicontinuous`, `Continuous.sub`, `ContinuousAt.lowerSemicontinuousAt`, `EReal.continuous_coe_iff`, `LowerSemicontinuous.lowerSemicontinuousAt`, `WeakDual.eval_continuous`, `continuous_const`, `lowerSemicontinuous_const`, `lowerSemicontinuous_iSup`

The proof also uses 172 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
