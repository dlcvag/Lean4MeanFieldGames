---
note: "Torus-C1-Integral-Partial-Derivative-Zero"
lean_digest: "sha256:6b075d39a367d8bfe9ce28577398e71c721fc80ccbde72dbfe9b1f9bc82edcb8"
---

<!-- generated:start -->
# Proof of Periodic derivatives integrate to zero over the cell

The record of the Lean proof of [[Torus-C1-Integral-Partial-Derivative-Zero]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_zero`, `zero_add`
- Mathlib.Analysis (17): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`
- Mathlib.Data (15): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (15): `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`
- Mathlib.Order (3): `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`
- Mathlib.Topology (8): `Continuous.comp`, `Continuous.finInsertNth`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 255 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
