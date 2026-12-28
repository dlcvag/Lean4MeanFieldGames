---
note: "Box-Lebesgue-Criterion-Riemann-Integrability"
lean_digest: "sha256:0f5acee2b12b8a150e8079136b78219a3904694544d7cf2c449ea1358e057740"
---

<!-- generated:start -->
# Proof of Lebesgue's criterion for Riemann integrability on a box

The record of the Lean proof of [[Box-Lebesgue-Criterion-Riemann-Integrability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`, in `AnalysisBase.Lp.RiemannLebesgue`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Riemann-Integrable-Bounded-And-Continuous-AE]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt`, `isBounded_iff_forall_norm_le`
- Mathlib.Data (1): `Set.mem_image_of_mem`

The proof also uses 48 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
