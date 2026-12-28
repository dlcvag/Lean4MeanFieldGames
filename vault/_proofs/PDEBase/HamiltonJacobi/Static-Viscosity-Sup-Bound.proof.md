---
note: "Static-Viscosity-Sup-Bound"
lean_digest: "sha256:15fa0a5a4454afec398e6c0de953a0e877271f16f5206f46bca44574c221180a"
---

<!-- generated:start -->
# Proof of Sup bound for bounded viscosity solutions of a coercive static equation

The record of the Lean proof of [[Static-Viscosity-Sup-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.staticViscosity_abs_le_sup_zero`, in `PDEBase.HamiltonJacobi.StaticLipschitz`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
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

- Mathlib.Algebra (43): `Even.pow_nonneg`, `OfNat.ofNat_ne_zero`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_neg`, `abs_of_pos`, `add_apply`, `add_pos'`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `le_of_forall_pos_le_add`, `map_neg`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `mul_self_le_mul_self`, `neg_mul`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_pos`, `smul_add`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_zero`, `two_smul`, `zero_add`, `zero_pow`
- Mathlib.Analysis (18): `Asymptotics.isLittleO_iff`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.norm_sq`, `Real.mul_self_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos_of_pos`, `continuous_norm`, `dist_zero_right`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_smul`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (20): `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.pow`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMaxOn`, `Metric.mem_ball_self`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `continuous_const`, `continuous_const_add`, `dist_nonneg`, `dist_self`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 421 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
