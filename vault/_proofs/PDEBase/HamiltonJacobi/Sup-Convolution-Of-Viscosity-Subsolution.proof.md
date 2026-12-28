---
note: "Sup-Convolution-Of-Viscosity-Subsolution"
lean_digest: "sha256:02ef70db7979f4fbbeec720448e5f1c93d2b026b80f8f22000302b0b20e4aa91"
---

<!-- generated:start -->
# Proof of The sup-convolution of a viscosity subsolution

The record of the Lean proof of [[Sup-Convolution-Of-Viscosity-Subsolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_shift`, in `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`
- `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_norm_le`, in `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`
- `PDEBase.HamiltonJacobi.lipschitzWith_quadraticSupConvolution`, in `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`
- `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_min`, in `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Quadratic-Sup-Convolution]]
- [[Static-Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Quadratic-Sup-Convolution-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (53): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_range_sub'`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `add_div`, `add_smul`, `add_sub_cancel`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `div_self`, `even_two_mul`, `exists_nat_gt`, `lt_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div_mul_eq_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `smul_add`, `sq_lt_sq'`, `sub_add_sub_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (14): `Continuous.norm`, `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_div`, `Real.sqrt_mul`, `Real.sqrt_nonneg`, `Real.sqrt_pos`, `dist_eq_norm`, `dist_zero_right`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (12): `Finset.card_range`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `ciSup_le`, `csInf_le`, `le_antisymm`, `le_ciSup`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (28): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.div_const`, `Continuous.fun_neg`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.upperSemicontinuous`, `Filter.Tendsto.add`, `IsCompact.bddBelow`, `IsCompact.image`, `IsOpen.mem_nhds`, `LipschitzWith.of_dist_le_mul`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Real.dist_eq`, `UpperSemicontinuous.add`, `UpperSemicontinuous.upperSemicontinuousOn`, `UpperSemicontinuousOn.exists_isMaxOn`, `continuous_const`, `continuous_id`, `continuous_id'`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 450 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
