---
note: "AG-Sector-Radial-Flow-Sign"
lean_digest: "sha256:86ee0d20793963e37df5c80ce2dfc82544b7b978f3f064f97b957ae45e5433d7"
---

<!-- generated:start -->
# Proof of Radial flow through a curved passage, either direction (Proposition 6.1)

The record of the Lean proof of [[AG-Sector-Radial-Flow-Sign]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.sectorStream_isMin_of_ne`, in `Papers.AshrafyanGomes2026.SectorSign`

## Prerequisites

### Used in the statement

- [[AG-Annular-Sector]]
- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-A]]
- [[AG-TD2-Variation]]
- [[AG-Class-B]]
- [[AG-Sector-Stream]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[AG-Sector-Radial-Flow]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Even.pow_nonneg`, `Function.support_fun_zero`, `Function.support_mul_subset_right`, `abs_lt`, `abs_mul`, `abs_of_neg`, `abs_of_pos`, `add_nonneg`, `add_zero`, `div_one`, `even_two_mul`, `mul_assoc`, `mul_comm`, `mul_neg`, `mul_one`, `mul_sub`, `neg_eq_zero`, `neg_mul`, `neg_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_pos`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg_eq_add`, `sub_self`, `zero_add`, `zero_div`
- Mathlib.Analysis (42): `Complex.arg_mul_cos_add_sin_mul_I`, `Complex.contDiffAt_log`, `Complex.cos_arg`, `Complex.exp_im`, `Complex.exp_re`, `Complex.isOpen_slitPlane`, `Complex.log_im`, `Complex.mem_slitPlane_iff_arg`, `Complex.norm_def`, `Complex.ofReal_cos`, `Complex.ofReal_sin`, `Complex.sin_arg`, `ContDiff.clm_apply`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiffAt.add`, `ContDiffAt.comp`, `ContDiffAt.continuousAt`, `ContDiffAt.restrict_scalars`, `Continuous.bounded_above_of_compact_support`, `Continuous.sqrt`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.contDiff`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.cos_add`, `Real.cos_neg`, `Real.cos_sub`, `Real.exp_zero`, `Real.sin_add`, `Real.sin_neg`, `Real.sin_sq_add_cos_sq`, `Real.sin_sub`, `Real.sqrt_eq_zero`, `Real.sqrt_sq`, `Real.sqrt_zero`, `contDiffAt_const`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `fderiv_const_mul`, `norm_zero`
- Mathlib.Basic (7): `Complex.div_ofNat_im`, `Complex.div_ofNat_re`, `Complex.ext`, `Complex.mul_im`, `Complex.mul_re`, `Complex.normSq_apply`, `Complex.ofReal_div`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_ofPred_eq`
- Mathlib.MeasureTheory (12): `Continuous.aestronglyMeasurable`, `IsOpen.measurableSet`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (17): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Ne.lt_or_gt`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne'`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (25): `Continuous.comp`, `Continuous.comp'`, `Continuous.congr`, `Continuous.continuousAt`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.prodMk`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.smul_apply`, `ContinuousOn.isOpen_inter_preimage`, `Filter.Tendsto.const_mul`, `HasCompactSupport.mul_left`, `HasCompactSupport.zero`, `IsClosed.closure_eq`, `IsOpen.preimage`, `IsOpen.prod`, `closure_mono`, `continuous_add`, `continuous_id'`, `continuous_mul_const`, `image_eq_zero_of_notMem_tsupport`, `isOpen_Ioo`

The proof also uses 432 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
