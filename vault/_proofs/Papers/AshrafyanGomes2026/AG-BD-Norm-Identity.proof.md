---
note: "AG-BD-Norm-Identity"
lean_digest: "sha256:d6e0fef76324bf4465a690430efb5d27ae5bfe812c86188f46859515a95ed5bf"
---

<!-- generated:start -->
# Proof of The BD norm of D^$^\perp$$\psi$ (equation 4.12)

The record of the Lean proof of [[AG-BD-Norm-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.bdNorm_perpGrad`, in `Papers.AshrafyanGomes2026.BDNorm`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-BD-Pairing]]
- [[AG-Test-Function]]
- [[AG-BD-Variation]]
- [[AG-BD-Norm]]
- [[AG-TD2-Pairing]]
- [[AG-TD2-Variation]]
- [[AG-Weak-Gradient]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Function.support_mul_subset_right`, `add_comm`, `div_one`, `div_pos`, `div_pow`, `mul_assoc`, `mul_le_mul'`, `mul_pow`, `neg_eq_zero`, `neg_sq`, `one_div`, `one_mul`, `one_ne_zero`, `one_pow`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`
- Mathlib.Analysis (21): `ContDiff.clm_apply`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffAt.isSymmSndFDerivAt`, `Continuous.bounded_above_of_compact_support`, `DifferentiableAt.const_mul`, `HasCompactSupport.fderiv_apply`, `Real.sq_sqrt`, `Real.sqrt_pos_of_pos`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `differentiableAt_const`, `fderiv_clm_apply`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `minSmoothness_of_isRCLikeNormedField`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (2): `ENNReal.mul_iSup`, `ENNReal.ofReal_mul`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_union`, `Set.union_subset`
- Mathlib.MeasureTheory (9): `Continuous.aestronglyMeasurable`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `LE.le.trans`, `iSup_congr_Prop`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `ne_of_gt`
- Mathlib.Topology (11): `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.smul_apply`, `HasCompactSupport.mul_left`, `HasCompactSupport.sub`, `IsClosed.union`, `closure_minimal`, `closure_mono`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`

The proof also uses 388 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
