---
note: "Torus-Smooth-Convolution"
lean_digest: "sha256:4dcb382eaab80152fcb8550912b16481e83c70c9c644fd8606e36c866daca41b"
---

<!-- generated:start -->
# Proof of Smoothness of torus convolution with a smooth periodic kernel

The record of the Lean proof of [[Torus-Smooth-Convolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusDensity.contDiff_convolution_lift`, in `AnalysisBase.Sobolev.TorusDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `le_abs_self`, `mul_comm`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_smul`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`, `zero_sub`
- Mathlib.Analysis (22): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.mul`, `ContDiffBump.contDiff`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.toFun.congr_simp`, `Continuous.norm`, `MeasureTheory.contDiffOn_convolution_right_with_param_comp`, `MeasureTheory.convolution_lsmul_swap`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `contDiffOn_const`, `contDiffOn_univ`, `contDiff_fst`, `contDiff_snd`, `continuous_norm`, `dist_zero_right`, `norm_neg`, `norm_norm`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (19): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (3): `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (9): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `image_eq_zero_of_notMem_tsupport`, `isCompact_univ_pi`, `isOpen_univ`

The proof also uses 335 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
