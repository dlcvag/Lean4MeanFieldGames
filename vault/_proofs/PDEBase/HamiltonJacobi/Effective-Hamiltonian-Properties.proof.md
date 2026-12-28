---
note: "Effective-Hamiltonian-Properties"
lean_digest: "sha256:f5be642f5b7ff3e934a516c71286314319bdc10700562552e9f6ba588a028c43"
---

<!-- generated:start -->
# Proof of Bounds, coercivity, continuity and Lipschitz bounds for the effective Hamiltonian

The record of the Lean proof of [[Effective-Hamiltonian-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`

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
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Strict-Extrema-Stability]]
- [[Static-Viscosity-Supersolution-Stability]]
- [[Effective-Hamiltonian-Characterization]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Discounted-Approximation-Rate]]
- [[Discounted-Cell-Problem]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (50): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Real.sSup_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `half_pos`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (23): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Filter.Tendsto.norm`, `LinearIsometryEquiv.continuous`, `LipschitzWith.neg`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `inner_neg_left`, `inner_smul_right`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_zero`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (35): `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.tendsto_of_subseq_tendsto`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `ciInf_le`, `ciSup_le`, `csSup_le`, `isMaxOn_iff`, `isMinOn_iff`, `le_ciInf`, `le_ciSup`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (88): `Bornology.IsBounded.bddAbove`, `Bornology.IsBounded.bddBelow`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Filter.Tendsto.bddAbove_range`, `Filter.Tendsto.dist`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.comp`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.subtype_val`, `LipschitzWith.uniformContinuous`, `LipschitzWith.uniformEquicontinuous`, `LipschitzWith.weaken`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isBounded_iff_subset_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `TendstoUniformly.tendsto_at`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `UniformEquicontinuous.equicontinuous`, `continuous_abs`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_iff_seqContinuous`, `continuous_snd`, `continuous_subtype_val`, `dist_add_right`, `dist_comm`, `dist_self`, `dist_sub_right`, `isCompact_iff_compactSpace`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto'`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 500 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
