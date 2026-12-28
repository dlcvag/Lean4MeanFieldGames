---
note: "Cylinder-First-Order-Lasry-Lions-Pairing"
lean_digest: "sha256:bb14260c7ec9bfc1676de2b51a3a0228b8b4433bf2e1377f3bcd15411e4d2d08"
---

<!-- generated:start -->
# Proof of First-order spacetime Lasry–Lions pairing on the cylinder

The record of the Lean proof of [[Cylinder-First-Order-Lasry-Lions-Pairing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing`, in `MFG.Uniqueness.TimeDependent`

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
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_assoc`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `one_ne_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_sub`
- Mathlib.Analysis (3): `ContDiff.differentiable`, `ContDiff.sub`, `fderiv_fun_sub`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (13): `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_one_iff_integrable`, `measurableSet_Ioo`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `Set.Ioo_subset_Icc_self`, `le_rfl`

The proof also uses 209 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
