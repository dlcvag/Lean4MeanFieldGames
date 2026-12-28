---
note: "Variation-Translation-Invariance"
lean_digest: "sha256:7b0156d61e6ed03559c0f75253e73fee31d48e5ae5b80866ee146c33b7bd85e7"
---

<!-- generated:start -->
# Proof of Translation and reflection invariance of the variation

The record of the Lean proof of [[Variation-Translation-Invariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_translation_invariance`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_congr`, `Finset.sum_const_zero`, `add_sub_cancel_right`, `neg_add_cancel_right`, `neg_neg`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_add_neg`, `zero_apply`
- Mathlib.Analysis (16): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.sub`, `ContinuousLinearMap.contDiff`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `contDiff_const`, `contDiff_id`, `contDiff_neg`, `fderiv_comp_add_right`, `fderiv_of_notMem_tsupport`, `hasFDerivAt_id`, `norm_neg`
- Mathlib.Data (1): `Set.ext`
- Mathlib.MeasureTheory (3): `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_neg_eq_self`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (3): `iSup_le`, `le_antisymm`, `le_iSup`
- Mathlib.Topology (8): `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.neg`, `Homeomorph.subRight_apply`, `tsupport_comp_eq_preimage`, `tsupport_comp_subset`, `tsupport_neg`

The proof also uses 178 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
