---
note: "Iterated-Deriv-Comp-Add-Smul"
lean_digest: "sha256:27a4778dc59b945593627d915d06dce63dec33a3ca64adcae1504fd632b99568"
---

<!-- generated:start -->
# Proof of Derivatives along a ray

The record of the Lean proof of [[Iterated-Deriv-Comp-Add-Smul]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.iteratedDeriv_comp_add_smul`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedDeriv_comp_add_smul_of_contDiffOn`, in `AnalysisBase.Holder.TaylorJets`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (7): `ContDiffAt.deriv_fderiv_add_smul`, `ContDiffAt.eventually`, `ContDiffAt.of_le`, `ContDiffOn.contDiffAt`, `Filter.EventuallyEq.deriv_eq`, `iteratedDeriv_succ`, `iteratedDeriv_zero`
- Mathlib.Order (2): `Filter.Eventually.mono`, `Filter.Tendsto.eventually`
- Mathlib.Topology (6): `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.fun_smul`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id'`

The proof also uses 70 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
