---
note: "Perron-Static-Viscosity-Solution"
lean_digest: "sha256:4a8b4fac2cc892155dcdaef3ef83d0743cf78ca5b0066690a99dfb3ea662bf59"
---

<!-- generated:start -->
# Proof of Perron's method for the static Hamilton–Jacobi equation

The record of the Lean proof of [[Perron-Static-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.perronStaticSupremum_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.PerronStatic`
- `PDEBase.HamiltonJacobi.exists_lipschitz_staticViscositySolution_perron`, in `PDEBase.HamiltonJacobi.PerronStatic`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Perron-Static-Subsolutions]]
- [[Perron-Static-Supremum]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_sub_cancel`, `add_zero`, `half_lt_self`, `half_pos`, `map_zero`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_ne_zero`, `one_pos`, `one_smul`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (26): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `DifferentiableAt.add_const`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `Real.norm_eq_abs`, `coe_nnnorm`, `contDiffOn_const`, `contDiff_const`, `convex_closedBall`, `dist_eq_norm`, `fderiv_add_const`, `fderiv_fun_const`, `fderiv_fun_neg`, `gradient.eq_1`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (1): `NNReal.coe_le_coe`
- Mathlib.Data (9): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.mem_compl_iff`, `eq_intCast`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (30): `Eq.ge`, `Eq.le`, `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.eventually_iff_exists_mem`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `bot_le`, `ciInf_le`, `csSup_le`, `le_ciSup`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (54): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.dist`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousOn.continuousAt`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsLocalMin.eq_1`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.weaken`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuousOn_const`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_self`, `dist_triangle`, `eventually_nhdsWithin_iff`, `intermediate_value_Icc`, `isCompact_sphere`, `isOpen_univ`, `lipschitzOnWith_iff_dist_le_mul`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 425 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
