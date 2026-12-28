---
note: "Young-Periodic-L1"
lean_digest: "sha256:20a8725bd5d329b6c1bcb1443a195fc6800975c4bbccb1a754af28a8ef25a676"
---

<!-- generated:start -->
# Proof of Youngs inequality for an integrable kernel and a periodic function

The record of the Lean proof of [[Young-Periodic-L1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.young_periodic_L1`, in `AnalysisBase.Domains.PeriodicConvolution`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Torus-Measure]]

## Theorems used in the proof

- [[Young-Periodic]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Int.ceil_eq_iff`, `add_comm`, `add_sub_cancel_right`, `inv_one`, `sub_add_cancel`
- Mathlib.Data (6): `Int.cast_add`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_left`, `Set.eq_univ_of_forall`
- Mathlib.MeasureTheory (13): `Continuous.measurable`, `Homeomorph.measurableEmbedding`, `MeasurableEmbedding.measurableSet_image`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.Measure.restrict_iUnion`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.lintegral_sum_measure`, `measurableSet_Ioc`
- Mathlib.Order (4): `Set.mem_iUnion`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (1): `ContinuousLinearEquiv.continuous`

The proof also uses 238 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
