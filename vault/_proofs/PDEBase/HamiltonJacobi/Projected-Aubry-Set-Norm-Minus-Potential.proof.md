---
note: "Projected-Aubry-Set-Norm-Minus-Potential"
lean_digest: "sha256:a5425a41ac80bf14914822c24f25647835e626456354b18fae34903876dbabeb"
---

<!-- generated:start -->
# Proof of The projected Aubry set of |p| - V(x)

The record of the Lean proof of [[Projected-Aubry-Set-Norm-Minus-Potential]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.projectedAubrySet_norm_sub`, in `PDEBase.HamiltonJacobi.AubrySet`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Projected-Aubry-Set]]

### Used only in the proof

- [[Notation]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Inf-Sup]]
- [[Effective-Hamiltonian-Convex]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Equiv.subRight_apply`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Int.one_le_abs`, `abs_le`, `abs_lt`, `add_assoc`, `add_mul`, `add_right_comm`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `half_lt_self`, `half_pos`, `le_abs_self`, `le_of_forall_pos_le_add`, `mul_nonneg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (29): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.continuous`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiff_const`, `continuous_norm`, `convexOn_univ_norm`, `convex_univ`, `differentiableAt_comp_add_right`, `dist_eq_norm`, `fderiv_add_const`, `fderiv_comp_add_right`, `gradient_fun_const'`, `inner_zero_left`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_sub_le`, `norm_zero`
- Mathlib.Basic (2): `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (13): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_congr`, `Set.mem_image`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (3): `MeasureTheory.ae_iff`, `MeasureTheory.measure_mono_null`, `Metric.measure_ball_pos`
- Mathlib.Order (31): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `csSup_le`, `csSup_singleton`, `le_antisymm`, `le_csSup`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `min_le_left`, `min_le_right`, `not_le`, `not_lt`
- Mathlib.Topology (63): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousLinearEquiv.continuous`, `Equiv.tsum_eq`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsOpen.mem_nhds`, `LipschitzWith.const`, `LipschitzWith.continuous`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Real.dist_eq`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `continuous_sub_right`, `dist_add_right`, `dist_comm`, `dist_pos`, `dist_self`, `dist_triangle`, `eventually_nhdsWithin_iff`, `isCompact_sphere`, `isCompact_univ_pi`, `isOpen_iff_mem_nhds`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tsum_congr`, `tsum_eq_single`, `tsum_nonneg`, `tsum_zero`

The proof also uses 455 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
