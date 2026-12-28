---
note: "Uniform-Estimates-Split-Constant"
lean_digest: "sha256:039df7f34bf5fc680752659de0ecc3b279049185aeeda3d911acdbc437394030"
---

<!-- generated:start -->
# Proof of Uniform estimates with a separate coercivity constant

The record of the Lean proof of [[Uniform-Estimates-Split-Constant]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Weak.PowerGrowth.uniform_estimates_split`, in `MFG.Weak.PowerGrowthAprioriSplit`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Power-Map]]
- [[Lp-Duality-Map]]
- [[Mathlib-Integral]]
- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Boundary-Extensions]]
- [[Power-Growth-Coercivity-Bounds]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-Regularity-H1]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]
- [[Power-Growth-Product-Space]]
- [[Power-Growth-MFG-Operator]]
- [[Torus-Gradient-Field]]
- [[Torus-Isotropic-Regularizer]]
- [[Power-Growth-Value-Regularizer]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Norm]]
- [[Uniform-Estimates-Split-Constant-Regularizer]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Finset.sum_congr`, `Real.ringHom_apply`, `abs_nonneg`, `add_apply`, `conj_trivial`, `lt_div_iff₀`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `neg_neg_of_pos`, `one_lt_mul_of_lt_of_le`, `sub_eq_zero_of_eq`, `sum_apply`, `zero_lt_one`
- Mathlib.Analysis (11): `IsGreatest.pi_norm`, `PiLp.norm_apply_le`, `PiLp.proj_apply`, `Real.rpow_add_one'`, `Real.rpow_inv_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `norm_nonneg`, `norm_zero`, `real_inner_self_eq_norm_mul_norm`, `real_inner_smul_left`
- Mathlib.Basic (9): `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.ennrealOfReal`, `Real.HolderConjugate.symm`, `Real.HolderTriple.lt`, `isEmpty_or_nonempty`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (12): `ContinuousLinearMap.lpPairing_eq_integral`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `max_choice`, `max_eq_left`, `ne_of_gt`

The proof also uses 298 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
