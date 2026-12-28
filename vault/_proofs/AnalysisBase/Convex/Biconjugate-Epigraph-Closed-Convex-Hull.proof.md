---
note: "Biconjugate-Epigraph-Closed-Convex-Hull"
lean_digest: "sha256:dd5fc8647f64900e682901de7af1bead8c90b966f603da9361770ee195c784e6"
---

<!-- generated:start -->
# Proof of Epigraph of the biconjugate as closed convex hull

The record of the Lean proof of [[Biconjugate-Epigraph-Closed-Convex-Hull]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull`, in `AnalysisBase.Convex.EkelandTemamComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Biconjugate-Greatest-Minorant]]
- [[Convexity-Epigraph]]
- [[Lower-Semicontinuity-Epigraph]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Right.add_pos_of_nonneg_of_pos`, `add_sub_cancel`, `add_zero`, `div_pos`, `map_add`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_div`, `one_mul`, `sub_eq_zero_of_eq`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (6): `Convex.closure`, `convexHull_empty`, `convexHull_min`, `convex_convexHull`, `subset_convexHull`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (9): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_ne_bot`, `EReal.sub_top`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `eq_top_iff`, `iInf_lt_iff`, `iInf₂_le`, `iSup_bot`, `le_iInf₂`, `le_iSup`, `le_of_not_gt`, `le_top`, `lt_of_not_ge`, `ne_bot_of_le_ne_bot`, `ne_top_of_le_ne_top`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.comp`, `Continuous.prodMk`, `Continuous.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `IsClosed.mem_of_tendsto`, `IsClosed.preimage`, `closure_empty`, `closure_minimal`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isClosed_closure`, `isClosed_le`, `subset_closure`, `tendsto_const_nhds`

The proof also uses 286 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
