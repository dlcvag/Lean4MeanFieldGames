---
note: "Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels"
lean_digest: "sha256:0a3b32d3a44b0f9fe928ce1cb6ba6e95fad75b3e830510e1f528b20303c3231d"
---

<!-- generated:start -->
# Proof of Continuity of a Lagrangian perturbation slice at zero via bounded superlevels

The record of the Lean proof of [[Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Perturbation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Convexity-Epigraph]]
- [[Lagrangian-Perturbation-Convex-LSC-Right]]
- [[Local-Lipschitz-Upper-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_mul`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `add_le_add`, `add_nonneg`, `add_sub_cancel`, `add_zero`, `div_lt_one`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_pos`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `lt_div_iff₀`, `map_add`, `map_zero`, `mul_div_cancel_left₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_one_mul`, `one_div_div`, `one_div_pos`, `one_mul`, `smul_eq_mul`, `smul_zero`, `sub_apply`, `sub_div`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_nonneg`, `sub_nonpos`, `sub_zero`, `zero_add`
- Mathlib.Analysis (16): `ConcaveOn.neg`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `LinearMap.dualEmbedding_surjective`, `Real.norm_eq_abs`, `dist_zero_right`, `geometric_hahn_banach_point_closed`, `isBounded_iff_forall_norm_le`, `norm_le_insert'`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (14): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_toReal`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_prod`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (25): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `iSup₂_le_iff`, `le_iSup₂_of_le`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_irrefl`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_bot_of_le_ne_bot`, `not_le`, `top_ne_bot`
- Mathlib.Topology (26): `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.neg`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.lowerSemicontinuousOn`, `IsClosed.inter`, `IsClosed.prod`, `LipschitzOnWith.continuousOn`, `LowerSemicontinuous.isClosed_preimage`, `LowerSemicontinuousOn.add`, `LowerSemicontinuousOn.comp`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_nhds_iff`, `StrongDual.toStrongDual_toWeakDual`, `UpperSemicontinuousOn.neg`, `continuous_coe_real_ereal`, `continuous_fst`, `continuous_snd`, `eventually_lt_nhds`, `isClosed_induced_iff`, `isClosed_univ`, `lowerSemicontinuous_restrict_iff`

The proof also uses 407 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
