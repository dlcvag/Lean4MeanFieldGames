---
note: "Convex-Weak-LSC"
lean_digest: "sha256:ffe913fecf2f06b5585bf23de2dcaad1a3e2f761823284e2459074a9ba8ef7d9"
---

<!-- generated:start -->
# Proof of Convex lower semicontinuous functions are weakly lower semicontinuous

The record of the Lean proof of [[Convex-Weak-LSC]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (4): `ConvexOn.convex_le`, `convex_empty`, `convex_univ`, `geometric_hahn_banach_closed_point`
- Mathlib.Data (7): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.toReal_le_toReal`, `Set.ext`, `Set.mem_empty_iff_false`
- Mathlib.Order (16): `Filter.Tendsto.eventually`, `Filter.isCobounded_ge_of_top`, `Filter.le_liminf_of_le`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.not_ge`, `LT.lt.not_gt`, `bot_le`, `exists_between`, `le_top`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `not_le`, `not_le_of_gt`
- Mathlib.Topology (2): `LowerSemicontinuous.isClosed_preimage`, `eventually_gt_nhds`

The proof also uses 110 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
