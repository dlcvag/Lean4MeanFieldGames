---
note: "Effective-Hamiltonian-No-Flat-Part"
lean_digest: "sha256:630b86227f620c0261f5e2e9a2ac9ef1aa6704a390a64341560a759c56a614ee"
---

<!-- generated:start -->
# Proof of No flat part along an unbounded curve of zeros of the potential (Theorem 4.26)

The record of the Lean proof of [[Effective-Hamiltonian-No-Flat-Part]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart`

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
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Convex]]
- [[Effective-Hamiltonian-Mechanical-Minimum]]
- [[Effective-Hamiltonian-Lagrangian-Average]]
- [[Mechanical-Hamiltonian-Legendre]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `abs_nonneg`, `abs_of_pos`, `add_mul`, `add_zero`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `inv_div`, `le_abs_self`, `le_div_iff₀`, `le_mul_of_one_le_right`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_div`, `neg_le_neg`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_eq_mul`, `smul_neg`, `smul_smul`, `smul_sub`, `sq_nonneg`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (23): `Convex.combo_interior_self_mem_interior`, `ConvexOn.pow`, `HasDerivAt.const_mul`, `HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.scomp`, `Real.norm_eq_abs`, `convexOn_univ_norm`, `convex_univ`, `dist_zero_right`, `hasDerivAt_id`, `innerSL_apply_apply`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_sq_real`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `real_inner_smul_right`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_iff_forall_notMem`, `Set.mem_univ`
- Mathlib.MeasureTheory (12): `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.congr`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`
- Mathlib.Order (27): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.atTop_div_const`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_gt_atTop`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.uIoc_of_le`, `csInf_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (21): `Continuous.continuousOn`, `Continuous.mul`, `Continuous.tendsto`, `ContinuousOn.comp`, `ContinuousOn.const_smul`, `ContinuousOn.mono`, `Filter.Tendsto.mul`, `Filter.Tendsto.smul`, `Filter.Tendsto.sub`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_atTop`, `continuous_const`, `continuous_id`, `dist_comm`, `interior_subset`, `le_of_tendsto_of_tendsto`, `mem_interior_iff_mem_nhds`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`

The proof also uses 429 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
