---
note: "Gagliardo-Nirenberg-Sobolev-Whole-Space"
lean_digest: "sha256:de0ea2c70d040ff6d4fbccdf448d1395437c3c8825a86e7f05fb1fd9290b9b20"
---

<!-- generated:start -->
# Proof of Sobolev–Gagliardo–Nirenberg inequality on $W^{1,p}(\mathbb R^N)$

The record of the Lean proof of [[Gagliardo-Nirenberg-Sobolev-Whole-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.w1p_eLpNorm_le_gradient_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_eq_zero`
- Mathlib.Basic (3): `ENNReal.inv_eq_zero`, `ENNReal.inv_top`, `ENNReal.natCast_ne_top`
- Mathlib.MeasureTheory (1): `MeasureTheory.Measure.restrict_univ`
- TauCeti.Analysis (2): `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient`, `TauCeti.W1p.mem_w1p0Submodule_top`

The proof also uses 86 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
