---
note: "Riemann-Integral-Eq-Lebesgue-Integral"
lean_digest: "sha256:d0bb348dc64a85ba44b9f79759469ecd386247e837e12fe748873d6d468a0c59"
---

<!-- generated:start -->
# Proof of Consistency of the Riemann and Lebesgue Integrals

The record of the Lean proof of [[Riemann-Integral-Eq-Lebesgue-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable`, in `AnalysisBase.Lp.RiemannLebesgue`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Riemann-Integral-Eq-Lebesgue-Integral]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Basic (1): `Unique.forall_iff`
- Mathlib.Data (2): `Set.ext`, `Set.mem_preimage`
- Mathlib.MeasureTheory (4): `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.MeasurePreserving.integrableOn_comp_preimage`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.volume_preserving_funUnique`
- Mathlib.Order (2): `Pi.le_def`, `Set.mem_Icc`

The proof also uses 63 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
