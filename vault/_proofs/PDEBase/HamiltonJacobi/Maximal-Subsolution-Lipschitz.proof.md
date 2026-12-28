---
note: "Maximal-Subsolution-Lipschitz"
lean_digest: "sha256:1b6fbb13d41925ae83206a68a8f7b924299788a3f6a6dd4e3cbdde7d514d3c3b"
---

<!-- generated:start -->
# Proof of The maximal subsolution with a vertex is a Lipschitz solution away from its vertex

The record of the Lean proof of [[Maximal-Subsolution-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.maximalSubsolution_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySupersolution`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_exists_lipschitzWith`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_lipschitzWith`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_self`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_le_mul_dist`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.lipschitzWith_of_isStaticViscositySubsolution_sub`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Global-Characterization]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_nonneg`, `add_le_add`, `add_sub_cancel`, `add_zero`, `half_lt_self`, `half_pos`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_ne_zero`, `one_pos`, `one_smul`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (23): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `DifferentiableAt.add_const`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `Real.norm_eq_abs`, `coe_nnnorm`, `contDiff_const`, `convex_closedBall`, `dist_eq_norm`, `fderiv_add_const`, `gradient.eq_1`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (1): `NNReal.coe_le_coe`
- Mathlib.Data (13): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_congr`, `Set.mem_compl_iff`, `Set.mem_image`, `Set.mem_singleton_iff`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (25): `Eq.ge`, `Eq.le`, `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciInf_le`, `csSup_le`, `csSup_singleton`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (51): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.dist`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousOn.continuousAt`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `IsOpen.sdiff`, `LipschitzWith.continuous`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_const_add`, `continuous_id`, `continuous_iff_continuousAt`, `dist_comm`, `dist_pos`, `dist_self`, `dist_triangle`, `eventually_nhdsWithin_iff`, `intermediate_value_Icc`, `isClosed_singleton`, `isCompact_sphere`, `isOpen_univ`, `lipschitzOnWith_iff_dist_le_mul`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 417 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
