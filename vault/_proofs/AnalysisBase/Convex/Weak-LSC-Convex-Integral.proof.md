---
note: "Weak-LSC-Convex-Integral"
lean_digest: "sha256:50339bc1a5e33e5f79c8865f66998c51f57d3e3b168dd2b104d3cfad1a5237bb"
---

<!-- generated:start -->
# Proof of Weak lower semicontinuity of convex integrals

The record of the Lean proof of [[Weak-LSC-Convex-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto`, in `AnalysisBase.Convex.WeakLowerSemicontinuity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Convex-On]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_le_add`, `add_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `one_mul`
- Mathlib.Analysis (2): `ConvexOn.continuousOn`, `geometric_hahn_banach_closed_point`
- Mathlib.Basic (4): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`
- Mathlib.MeasureTheory (15): `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `Continuous.comp_aestronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_liminf_le'`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`
- Mathlib.Order (17): `Filter.Eventually.frequently`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.add`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.isCobounded_ge_of_top`, `Filter.le_liminf_of_le`, `Filter.liminf_le_of_frequently_le'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.not_ge`, `LT.lt.not_gt`, `exists_between`, `le_refl`, `not_le_of_gt`
- Mathlib.Topology (11): `Continuous.comp`, `Continuous.mul`, `Continuous.tendsto`, `ENNReal.continuous_ofReal`, `Filter.Tendsto.liminf_eq`, `continuousOn_univ`, `continuous_const`, `eventually_gt_nhds`, `isClosed_of_closure_subset`, `isOpen_univ`, `mem_closure_iff_seq_limit`

The proof also uses 181 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
