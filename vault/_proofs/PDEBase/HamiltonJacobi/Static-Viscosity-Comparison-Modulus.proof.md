---
note: "Static-Viscosity-Comparison-Modulus"
lean_digest: "sha256:3f524728dcd25915a2d6814a5bc821e84d26a49c6f7509b25d700992a519add7"
---

<!-- generated:start -->
# Proof of Comparison for the static Hamilton–Jacobi equation under a modulus condition

The record of the Lean proof of [[Static-Viscosity-Comparison-Modulus]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus`, in `PDEBase.HamiltonJacobi.StaticComparisonModulus`
- `PDEBase.HamiltonJacobi.staticViscosity_unique_of_modulus`, in `PDEBase.HamiltonJacobi.StaticComparisonModulus`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (60): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `OfNat.ofNat_ne_zero`, `abs_le`, `abs_lt`, `abs_of_nonneg`, `abs_of_pos`, `add_apply`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_eq_inv_mul`, `div_lt_div_iff₀`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `le_div_iff₀`, `map_add`, `map_sub`, `mul_div_assoc'`, `mul_div_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_self_le_mul_self`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_ne_zero`, `pow_pos`, `smul_add`, `smul_apply`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_pos`, `two_smul`, `zero_add`, `zero_div`, `zero_pow`
- Mathlib.Analysis (29): `Asymptotics.isLittleO_iff`, `Continuous.norm`, `HasFDerivAt.add`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.neg`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `Real.mul_self_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_one`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `dist_eq_norm`, `dist_zero_right`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_Ici`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (28): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `Filter.Tendsto.add`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `Metric.mem_closedBall_self`, `Metric.tendsto_nhdsWithin_nhds`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.continuous`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_snd`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 417 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
