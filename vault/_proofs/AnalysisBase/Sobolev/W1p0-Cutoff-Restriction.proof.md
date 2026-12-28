---
note: "W1p0-Cutoff-Restriction"
lean_digest: "sha256:fd5ce926afc7f4cc9923f3f430ff4ebf7fe835d8b447d6626f94f56efa2195b2"
---

<!-- generated:start -->
# Proof of Restriction of a cut-off W^{1,p}_0 function to a smaller open set

The record of the Lean proof of [[W1p0-Cutoff-Restriction]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_mem_w1p0Submodule_inf_of_tsupport_subset`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.BoundaryLEOn.restrict`, in `AnalysisBase.Sobolev.BoundaryInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Inequality-Sobolev-Sense]]
- [[Sobolev-Restriction-Open-Sets]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_assoc`, `one_mul`, `smul_eq_mul`
- Mathlib.Analysis (6): `ContDiff.mul`, `ContDiff.of_le`, `TestFunction.coe_mk`, `TestFunction.contDiff`, `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`
- Mathlib.Basic (1): `SetLike.coe_subset_coe`
- Mathlib.Data (3): `Nat.cast_one`, `Set.inter_subset_left`, `Set.inter_subset_right`
- Mathlib.MeasureTheory (3): `MeasureTheory.Lp.ext`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.ae_mono`
- Mathlib.Order (8): `Filter.Eventually.filter_mono`, `Filter.EventuallyEq.filter_mono`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `inf_le_left`, `le_rfl`, `le_top`
- Mathlib.Topology (9): `ClosedSubmodule.isClosed`, `HasCompactSupport.mul_left`, `IsClosed.preimage`, `TopologicalSpace.Opens.coe_inf`, `TopologicalSpace.Opens.isOpen`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `tsupport_mul_subset_left`, `tsupport_mul_subset_right`
- TauCeti.Analysis (11): `ContDiff.exists_abs_le_and_norm_gradient_le`, `IsCompact.exists_contDiff_cutoff`, `TauCeti.W1p.contDiffSMulL_apply`, `TauCeti.W1p.contDiffSMul_ofTestFunctionₗ`, `TauCeti.W1p.ext_value`, `TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule`, `TauCeti.W1p.value_contDiffSMul_ae`, `TauCeti.W1p.value_ofTestFunctionₗ`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.testFunctionLp_apply_ae`, `TauCeti.w1p0Submodule_subset_of_isClosed`

The proof also uses 156 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
