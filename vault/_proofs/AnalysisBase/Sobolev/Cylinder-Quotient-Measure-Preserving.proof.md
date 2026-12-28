---
note: "Cylinder-Quotient-Measure-Preserving"
lean_digest: "sha256:93c763d31f7646946918a18d4a82c4c7f96ae43a2a84b023b288a51465a790c3"
---

<!-- generated:start -->
# Proof of The cylinder quotient preserves measure

The record of the Lean proof of [[Cylinder-Quotient-Measure-Preserving]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_quotient_measurePreserving`, in `AnalysisBase.Sobolev.CylinderTransport`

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

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `one_smul`, `zero_add`
- Mathlib.Analysis (1): `AddCircle.volume_eq_smul_haarAddCircle`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (7): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`

The proof also uses 137 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
