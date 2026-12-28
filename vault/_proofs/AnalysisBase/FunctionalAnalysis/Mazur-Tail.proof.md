---
note: "Mazur-Tail"
lean_digest: "sha256:447aad08d848f5b8d9b6cee96ac332bbf0ff53a5c93c698836d7ab4b44d0b87d"
---

<!-- generated:start -->
# Proof of Mazur's lemma

The record of the Lean proof of [[Mazur-Tail]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `LinearEquiv.injective`, `Right.add_pos_of_nonneg_of_pos`, `div_pos`
- Mathlib.Analysis (5): `Convex.toWeakSpace_closure`, `SeparatingDual.eq_iff_forall_dual_eq`, `convex_convexHull`, `subset_convexHull`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.Order (5): `Eq.trans_le`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`
- Mathlib.Topology (7): `Metric.mem_closure_iff`, `WeakBilin.tendsto_iff_forall_eval_tendsto`, `dist_comm`, `dist_nonneg`, `mem_closure_of_tendsto`, `squeeze_zero`, `tendsto_iff_dist_tendsto_zero`

The proof also uses 144 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
