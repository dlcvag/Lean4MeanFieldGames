---
note: "Cylinder-Time-Integral-Slice-In-Lp"
lean_digest: "sha256:8e4ed0c39811ce2a36dd94bb693d6ab4a7e3d7f01fe430ac504798c86e6a6dc0"
---

<!-- generated:start -->
# Proof of Time integrals of cylinder Lp functions are spatially Lp

The record of the Lean proof of [[Cylinder-Time-Integral-Slice-In-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderRepresentative.memLp_intervalSlice`, in `AnalysisBase.Sobolev.CylinderRepresentative`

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

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cylinder-Time-Integral-Slice-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `inv_le_one_of_one_le₀`, `inv_zero`, `sub_nonneg`
- Mathlib.Analysis (1): `ENNReal.rpow_lt_top_of_nonneg`
- Mathlib.Basic (4): `ENNReal.mul_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_mono`, `eq_or_ne`
- Mathlib.MeasureTheory (2): `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.eq_1`
- Mathlib.Order (1): `LE.le.trans_lt`

The proof also uses 76 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
