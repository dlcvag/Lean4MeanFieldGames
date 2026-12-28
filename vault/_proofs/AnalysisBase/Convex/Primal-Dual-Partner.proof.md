---
note: "Primal-Dual-Partner"
lean_digest: "sha256:163278bc120200452e0c2c70dc08bd0446ea647b31593641d4df010e0f2e9feb"
---

<!-- generated:start -->
# Proof of Dual partners of primal minimizers

The record of the Lean proof of [[Primal-Dual-Partner]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.primal_minimizer_has_dual_partner`, in `AnalysisBase.Convex.Optimality`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `abs_div`, `abs_neg`, `abs_of_pos`, `add_zero`, `inv_mul_cancel₀`, `inv_pos`, `map_add`, `map_sub`, `map_zero`, `mul_add`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_pos_iff`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (3): `Convex.closure_interior_eq_closure_of_nonempty_interior`, `Convex.interior`, `geometric_hahn_banach_point_open`
- Mathlib.Data (9): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.toReal_le_toReal`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (10): `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_not_gt`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `not_lt_of_ge`
- Mathlib.Topology (18): `Continuous.continuousAt`, `Continuous.prodMk`, `ContinuousAt.comp`, `ContinuousAt.const_add`, `Ioi_mem_nhds`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `closure_minimal`, `continuousAt_id'`, `continuous_const`, `continuous_id`, `eventually_lt_nhds`, `isClosed_le`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`, `subset_closure`

The proof also uses 319 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
