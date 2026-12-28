---
note: "Interval-Sobolev-Duality-Characterization"
lean_digest: "sha256:d28d15aaee025d09a804429faf532c1e398bda723401412f13f980411f80b305"
---

<!-- generated:start -->
# Proof of Duality Characterization of W^{1,p}(a, b)

The record of the Lean proof of [[Interval-Sobolev-Duality-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_sobolev_duality_characterization`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_neg`, `map_add`, `map_sub`, `mul_le_mul_of_nonneg_right`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (18): `ContDiff.add`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.smul`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `HasCompactSupport.deriv`, `LinearMap.mkContinuous_norm_le`, `Real.norm_eq_abs`, `contDiff_const`, `deriv_add`, `deriv_const_mul`, `exists_extension_norm_eq`, `norm_le_zero_iff`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (6): `ENNReal.HolderConjugate.conjExponent`, `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.union_subset`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (20): `Continuous.memLp_of_hasCompactSupport`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `intervalIntegral.integral_of_le`
- Mathlib.Order (7): `Eq.le`, `Eq.trans_le`, `Filter.EventuallyEq.mul`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `le_rfl`
- Mathlib.Topology (6): `HasCompactSupport.add`, `HasCompactSupport.smul_left`, `HasCompactSupport.zero`, `tsupport_add`, `tsupport_smul_subset_right`, `tsupport_zero`

The proof also uses 269 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
