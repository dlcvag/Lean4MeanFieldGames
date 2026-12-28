---
note: "Cylinder-Classical-Spatial-Green"
lean_digest: "sha256:54877f980b5f3bd4fc8c2e23fde60fb1b214e0694b4bc0974e5c8cdd523571fe"
---

<!-- generated:start -->
# Proof of Spatial Green formula for periodic C1 tests on the cylinder

The record of the Lean proof of [[Cylinder-Classical-Spatial-Green]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Torus-C1-Cell-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `mul_one`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (12): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.prodMk`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `hasFDerivAt_prodMk_right`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (10): `ContinuousLinearMap.memLp_of_bilin`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.memLp_one_iff_integrable`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `le_rfl`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 267 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
