---
note: "Slater-Iff-Polar-Cone-Anticoercivity"
lean_digest: "sha256:d970909b517ae9e56fab60bdf1d106a149bca9208497c70abffffdbe3f057f17"
---

<!-- generated:start -->
# Proof of Equivalence of Slater's condition and polar-cone anti-coercivity

The record of the Lean proof of [[Slater-Iff-Polar-Cone-Anticoercivity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.slater_iff_polar_anticoercive`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `abs_div`, `abs_mul`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `add_mul`, `add_pos'`, `add_zero`, `div_le_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `half_pos`, `le_div_iff₀`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_apply`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_one_mul`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (10): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Real.norm_eq_abs`, `dist_eq_norm`, `geometric_hahn_banach_closed_point`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (23): `Eq.le`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_inf_principal`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atBot`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (5): `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_nhds_iff`, `mem_interior_iff_mem_nhds`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
