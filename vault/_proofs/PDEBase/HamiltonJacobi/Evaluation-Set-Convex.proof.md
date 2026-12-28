---
note: "Evaluation-Set-Convex"
lean_digest: "sha256:62a2d0b38986172df710baca06245a8c5e53fbc6d8cdf00b97f2f9ca7bf56fa8"
---

<!-- generated:start -->
# Proof of The subsolution set of the discounted problem is convex

The record of the Lean proof of [[Evaluation-Set-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.convex_evalSet`, in `PDEBase.HamiltonJacobi.EvaluationCones`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Cost-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Evaluation-Cones]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Convex-Subsolution-Ae-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Int.fract_lt_one`, `Int.fract_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.add_mem`, `Submodule.smul_mem`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_comm`, `add_sub_sub_cancel`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos`, `map_add`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `zero_add`, `zero_sub`
- Mathlib.Analysis (25): `Continuous.inner`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `LipschitzWith.ae_differentiableAt`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `inner_add_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (9): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_congr`, `Set.mem_compl_iff`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (30): `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `ciInf_le`, `csSup_le`, `le_ciInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `subset_rfl`, `sup_of_le_left`
- Mathlib.Topology (39): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Bornology.isBounded_def`, `Continuous.add`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.smul`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.bddAbove`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.image_of_continuousOn`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.isBounded_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_add_right`, `dist_comm`, `dist_self`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 435 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
