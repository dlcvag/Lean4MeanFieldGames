---
note: "Convolution-Essential-Support-Subset"
lean_digest: "sha256:00a89dafb1ba45cb6f01c1fa1dc6bf81d5ea6f8771d3658c5131b5d5f33800c8"
---

<!-- generated:start -->
# Proof of Essential Support of a Convolution

The record of the Lean proof of [[Convolution-Essential-Support-Subset]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.essential_support_convolution_subset`, in `AnalysisBase.Lp.ConvolutionSupport`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Essential-Support]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Set.add_mem_add`, `add_sub_cancel`
- Mathlib.Analysis (1): `MeasureTheory.convolution_lsmul`
- Mathlib.Data (1): `Set.inter_subset_left`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (7): `IsOpen.measurableSet`, `MeasureTheory.Measure.isOpen_compl_support`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.support_restrict_subset`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_eq_zero_of_ae`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`
- Mathlib.Topology (1): `closure_mono`

The proof also uses 125 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
