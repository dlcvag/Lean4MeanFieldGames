---
note: "Vanishing-Discount-Limit-Characterization"
lean_digest: "sha256:cb20afd39f27f072f518e2ee6e4fbbb57bc7c57fff45fb2f070dfc6ed724afa1"
---

<!-- generated:start -->
# Proof of The vanishing discount limit is the largest subsolution that is nonpositive against the minimizing measures

The record of the Lean proof of [[Vanishing-Discount-Limit-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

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
- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Cost-Hamiltonian]]
- [[Evaluation-Cones]]
- [[Mathlib-Convex-On]]
- [[Periodic-Lipschitz-Subsolutions]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Discounted-Approximation-Rate]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Evaluation-Cone-Convex-Cone]]
- [[Discounted-Cell-Solution-Characterization]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Strict-Extrema-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (61): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Real.ringHom_apply`, `Submodule.add_mem`, `Submodule.coe_neg`, `Submodule.coe_sub`, `Submodule.smul_mem`, `abs_div`, `abs_le`, `abs_lt`, `abs_mul`, `abs_of_pos`, `add_sub_add_right_eq_sub`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_iff₀`, `div_neg`, `div_neg_of_neg_of_pos`, `div_one`, `div_pos`, `half_pos`, `inv_neg`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_add`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_neg_of_pos_of_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_abs_le`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_nonpos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_eq_zero`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (20): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.inner`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiffOn_const`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `hasFDerivAt_const`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`, `riesz_extension`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (10): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `LinearPMap.mkSpanSingleton'_apply`, `LinearPMap.mkSpanSingleton'_apply_self`, `Submodule.mem_span_singleton`, `Submodule.mem_span_singleton_self`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (42): `Eq.ge`, `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_atTop`, `Filter.le_principal_iff`, `Filter.mem_map`, `Filter.mp_mem`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.tendsto_of_subseq_tendsto`, `Filter.univ_mem`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `StrictMono.tendsto_atTop`, `Ultrafilter.of_le`, `csSup_le`, `le_antisymm`, `le_csSup`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `subset_rfl`
- Mathlib.Topology (94): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.dist`, `Filter.Tendsto.mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Ioo_mem_nhdsGT`, `IsCompact.bddAbove`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.image_of_continuousOn`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsCompact.ultrafilter_le_nhds`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.comp`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.subtype_val`, `LipschitzWith.uniformContinuous`, `LipschitzWith.uniformEquicontinuous`, `LipschitzWith.weaken`, `Metric.ball_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall_self`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `TendstoUniformly.tendsto_at`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `UniformEquicontinuous.equicontinuous`, `UniformFun.tendsto_iff_tendstoUniformly`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_snd`, `continuous_subtype_val`, `dist_add_right`, `dist_comm`, `dist_sub_right`, `ge_of_tendsto`, `isCompact_iff_compactSpace`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto'`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 581 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
