---
note: "Norm-Minus-Potential-Maximal-Subsolution"
lean_digest: "sha256:84c22b2e04d8d627560c24d96e53d82b7c90ba53360edb2df8d0a6dfca2c0d7e"
---

<!-- generated:start -->
# Proof of For H = |p| - V with V >= 0, m_0 is a global solution exactly when V(0) = 0

The record of the Lean proof of [[Norm-Minus-Potential-Maximal-Subsolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution_iff`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_not_isStaticViscositySupersolution`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.zero_mem_globalLipschitzSubsolutions_norm_sub`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.zero_mem_admissibleSubsolutionLevels_norm_sub`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_nonneg`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`
- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_zero`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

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
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Maximal-Subsolution-Global-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `abs_le`, `add_zero`, `map_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (10): `Real.norm_eq_abs`, `contDiffOn_const`, `fderiv_fun_const`, `inner_zero_left`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_zero`, `tendsto_norm_cobounded_atTop`, `uniformContinuous_norm`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.Subset.antisymm`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.univ_mem'`, `le_ciInf`, `le_csSup`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`
- Mathlib.Topology (18): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `IsOpen.sdiff`, `LipschitzWith.const`, `Metric.isBounded_closedBall`, `UniformContinuous.comp`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `isClosed_singleton`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
