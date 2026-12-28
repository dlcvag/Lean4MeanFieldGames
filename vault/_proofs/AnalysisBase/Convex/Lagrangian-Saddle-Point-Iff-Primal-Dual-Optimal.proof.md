---
note: "Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal"
lean_digest: "sha256:5322d438f1d9e9f9f3bf5bbd8f4b89563b5faa818063c6bf948bff86f61d13b6"
---

<!-- generated:start -->
# Proof of Saddle points of the Lagrangian characterize primal-dual optimality

The record of the Lean proof of [[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff`, in `AnalysisBase.Convex.Lagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Perturbed-Problem]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

## Theorems used in the proof

- [[Biconjugate]]
- [[Convexity-Epigraph]]
- [[Saddle-Point-Iff-Primal-Dual-Optimal]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_smul`, `map_zero`, `neg_neg`, `one_smul`, `sub_zero`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Data (11): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_zero`, `EReal.neg_le_neg_iff`, `EReal.top_add_of_ne_bot`, `Set.mem_univ`
- Mathlib.Order (12): `eq_top_iff`, `iInf_congr_Prop`, `iInf_le`, `iInf_univ`, `iSup_congr_Prop`, `iSup_le`, `iSup_prod`, `iSup_univ`, `le_antisymm`, `le_iInf`, `le_iSup`, `le_iSup_of_le`
- Mathlib.Topology (4): `Continuous.prodMk`, `LowerSemicontinuous.comp`, `continuous_const`, `continuous_id`

The proof also uses 175 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
