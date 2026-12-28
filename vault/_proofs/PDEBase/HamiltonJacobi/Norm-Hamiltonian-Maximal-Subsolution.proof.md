---
note: "Norm-Hamiltonian-Maximal-Subsolution"
lean_digest: "sha256:92f2117f8042c5ce0301a9792985f4c5f1ef131eefd4b49eb51674c2c32deed2"
---

<!-- generated:start -->
# Proof of Maximal subsolutions for the Hamiltonian H(x, p) = |p|

The record of the Lean proof of [[Norm-Hamiltonian-Maximal-Subsolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.norm_mem_admissibleSubsolutionLevels_iff`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.metricSubsolution_norm`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.maximalSubsolution_norm`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.norm_isStaticViscositySolution_eikonal_punctured`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.norm_not_isStaticViscositySupersolution_eikonal_univ`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Frechet-Subdifferential-Within]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Maximal-Subsolution-Global-Characterization]]
- [[Norm-Frechet-Differentials]]
- [[Norm-Eikonal-Viscosity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `abs_le`, `abs_mul`, `abs_neg`, `abs_of_nonneg`, `abs_of_pos`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_mul_cancel₀`, `inv_pos`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_abs_le`, `neg_zero`, `sub_self`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (17): `LipschitzWith.ae_differentiableAt`, `Real.norm_eq_abs`, `abs_norm_sub_norm_le`, `contDiffOn_const`, `dist_eq_norm`, `dist_zero_right`, `fderiv_fun_const`, `inner_smul_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `real_inner_self_eq_norm_sq`, `tendsto_norm_cobounded_atTop`, `uniformContinuous_norm`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_singleton_iff`
- Mathlib.MeasureTheory (3): `IsOpen.measure_pos`, `MeasureTheory.ae_iff`, `MeasureTheory.measure_mono_null`
- Mathlib.Order (15): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LT.lt.ne'`, `csSup_le`, `le_antisymm`, `le_ciInf`, `le_csSup`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`
- Mathlib.Topology (26): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `IsOpen.sdiff`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.closedBall_zero`, `Metric.eventually_nhds_iff`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Real.dist_eq`, `UniformContinuous.comp`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `isClosed_singleton`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 371 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
