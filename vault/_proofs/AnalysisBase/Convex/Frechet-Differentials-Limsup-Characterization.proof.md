---
note: "Frechet-Differentials-Limsup-Characterization"
lean_digest: "sha256:6f91a67cf13080ba414931fcd750481df825a2475c7e7707ad4435f6e898d4f0"
---

<!-- generated:start -->
# Proof of Upper and lower limit form of the Fréchet differentials

The record of the Lean proof of [[Frechet-Differentials-Limsup-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.isSupergradient_iff_limsup_ereal_le_zero`, in `AnalysisBase.Convex.FrechetDifferentials`
- `AnalysisBase.Convex.isSubgradient_iff_zero_le_liminf_ereal`, in `AnalysisBase.Convex.FrechetDifferentials`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Supergradient]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `le_of_forall_pos_le_add`, `neg_neg`, `neg_zero`, `one_pos`, `sub_ne_zero`, `sub_self`, `zero_add`
- Mathlib.Analysis (4): `inner_neg_left`, `inner_zero_right`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (6): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_pos`, `EReal.neg_le_neg_iff`, `Nat.cast_zero`
- Mathlib.Order (13): `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_lt_of_limsup_lt`, `Filter.isBounded_le_of_top`, `Filter.isCobounded_le_of_bot`, `Filter.limsup_le_of_le`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `bot_le`, `le_of_not_gt`, `lt_of_le_of_lt`, `not_le_of_gt`
- Mathlib.Topology (7): `EReal.limsup_neg`, `Filter.Tendsto.add`, `Filter.Tendsto.sub`, `eventually_nhdsWithin_iff`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`

The proof also uses 189 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
