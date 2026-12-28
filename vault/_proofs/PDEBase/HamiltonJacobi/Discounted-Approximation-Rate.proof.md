---
note: "Discounted-Approximation-Rate"
lean_digest: "sha256:a810e005a8a37730971409d05a263e6a81f6e08d439c8216f37fd6b4532eefb0"
---

<!-- generated:start -->
# Proof of Rate of the discounted approximation of the effective Hamiltonian

The record of the Lean proof of [[Discounted-Approximation-Rate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`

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

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Characterization]]
- [[Static-Viscosity-Comparison-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_one`, `inv_nonneg`, `inv_pos`, `inv_smul_smul₀`, `le_abs_self`, `le_div_iff₀`, `le_of_mul_le_mul_left`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_abs_le`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_add`, `smul_zero`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (10): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `inner_smul_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_smul`, `norm_sub_le`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (18): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (38): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousOn`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuous_const`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 356 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
