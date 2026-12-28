---
note: "Lipschitz-Left-Inverse-Derivative"
lean_digest: "sha256:e647fcda43f769a6d303f7d56c6cf3a8d8d49102bc28103ac9884529c5b60404"
---

<!-- generated:start -->
# Proof of Derivative of a left inverse of a locally Lipschitz map

The record of the Lean proof of [[Lipschitz-Left-Inverse-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.ae_fderiv_comp_eq_id_of_locallyLipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzInverseDerivative`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lipschitz-Derivative-Zero-Set]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Nat.le_ceil`, `sub_eq_zero`
- Mathlib.Analysis (10): `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `HasFDerivAt.comp`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `LipschitzOnWith.ae_differentiableWithinAt`, `LocallyLipschitz.sub`, `dist_zero_right`, `finrank_euclideanSpace`, `hasFDerivAt_id`
- Mathlib.Data (7): `Finset.countable_toSet`, `Fintype.card_fin`, `Set.ext`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_iUnion₂`, `Set.mem_univ`
- Mathlib.MeasureTheory (10): `IsClosed.measurableSet`, `IsOpen.measurableSet`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_ball_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.measure_biUnion_null_iff`, `MeasureTheory.measure_mono_null`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`
- Mathlib.Topology (15): `Continuous.comp`, `IsCompact.elim_nhds_subcover`, `IsOpen.mem_nhds`, `LipschitzOnWith.mono`, `LipschitzWith.id`, `LipschitzWith.locallyLipschitz`, `LocallyLipschitz.comp`, `LocallyLipschitz.continuous`, `Metric.mem_closedBall`, `TopologicalSpace.countable_cover_nhds`, `continuous_id`, `interior_mem_nhds`, `interior_subset`, `isClosed_eq`, `isOpen_interior`
- TauCeti.MeasureTheory (1): `LipschitzOnWith.addHaar_image_eq_zero`

The proof also uses 152 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
