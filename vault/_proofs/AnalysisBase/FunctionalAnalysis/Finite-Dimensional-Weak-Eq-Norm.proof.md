---
note: "Finite-Dimensional-Weak-Eq-Norm"
lean_digest: "sha256:8242f6d22f2e024770890019497e7f345ce467cfc6bdc9d46c890bfafd25e198"
---

<!-- generated:start -->
# Proof of Coincidence of Weak and Norm Topologies in Finite Dimensions

The record of the Lean proof of [[Finite-Dimensional-Weak-Eq-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `LinearEquiv.symm_apply_apply`
- Mathlib.Data (1): `Set.ext`
- Mathlib.LinearAlgebra (1): `Module.Basis.sum_repr`
- Mathlib.Order (1): `Filter.Tendsto.comp`
- Mathlib.Topology (11): `Continuous.smul`, `Continuous.tendsto`, `Filter.Tendsto.smul_const`, `IsOpen.preimage`, `LinearMap.continuous_of_finiteDimensional`, `TopologicalSpace.ext_iff`, `WeakBilin.eval_continuous`, `continuous_const`, `continuous_finsetSum`, `isOpen_induced_iff`, `tendsto_finsetSum`

The proof also uses 120 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
