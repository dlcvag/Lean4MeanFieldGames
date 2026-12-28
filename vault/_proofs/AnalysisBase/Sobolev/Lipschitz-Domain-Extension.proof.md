---
note: "Lipschitz-Domain-Extension"
lean_digest: "sha256:401177a15697c8387ef26b045848f464860a57d727f2815fbc74fdb254ac6fd0"
---

<!-- generated:start -->
# Proof of Extension of Sobolev functions from a bounded Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Extension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_extensionL_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Sobolev-Restriction-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_singleton`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_zero`, `finsum_eq_sum_of_fintype`, `mul_assoc`, `one_mul`, `smul_eq_mul`, `sum_apply`
- Mathlib.Analysis (16): `AffineIsometryEquiv.apply_symm_apply`, `AffineIsometryEquiv.continuous`, `AffineIsometryEquiv.map_vadd`, `AffineIsometryEquiv.symm_apply_apply`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.bounded_above_of_compact_support`, `HasCompactSupport.fderiv`, `LinearIsometryEquiv.contDiff`, `Real.norm_eq_abs`, `contDiff_const`, `norm_fderiv_le_of_lipschitz`, `norm_map`, `norm_nonneg`
- Mathlib.Basic (1): `SetLike.coe_subset_coe`
- Mathlib.Data (6): `Finset.univ_unique`, `Set.ext`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mapsTo_preimage`, `Set.mem_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Geometry (4): `ContMDiffMap.contMDiff`, `SmoothPartitionOfUnity.exists_isSubordinate`, `SmoothPartitionOfUnity.sum_eq_one`, `contMDiff_iff_contDiff`
- Mathlib.MeasureTheory (13): `IsOpen.measurableSet`, `LinearIsometryEquiv.measurePreserving`, `MeasurableSet.diff`, `MeasureTheory.Lp.ext`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.QuasiMeasurePreserving.restrict`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.ae_restrict_union_iff`, `MeasureTheory.measurePreserving_add_right`
- Mathlib.Order (10): `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `Set.mem_iUnion`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_top`
- Mathlib.Topology (25): `Bornology.IsBounded.closure`, `Bornology.IsBounded.subset`, `HasCompactSupport.comp_homeomorph`, `Homeomorph.isOpenMap`, `IsClosed.preimage`, `IsCompact.elim_finite_subcover`, `IsOpen.frontier_eq`, `IsOpen.inter`, `Isometry.lipschitzWith`, `IsometryEquiv.isometry`, `LipschitzWith.continuous`, `Metric.isBounded_ball`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `TopologicalSpace.Opens.isOpen`, `closure_minimal`, `frontier_subset_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isClosed_frontier`, `isClosed_tsupport`, `lipschitzOnWith_univ`, `subset_closure`, `subset_tsupport`
- TauCeti.Analysis (9): `TauCeti.W1p.contDiffSMulL_apply`, `TauCeti.W1p.ext_value`, `TauCeti.W1p.restrictL_normalEpigraphExtensionL`, `TauCeti.W1p.value_compMeasurePreservingL_ae`, `TauCeti.W1p.value_contDiffSMul_ae`, `TauCeti.W1p.value_finsetSum_ae`, `TauCeti.W1p.value_localizeL_ae`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.mem_normalEpigraph`

The proof also uses 290 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
