---
note: "WeakStar-Convergence-Properties"
lean_digest: "sha256:15f786af0ab672b878a85636cfff5e1856e4391c32ac08c0599976c744f09e6c"
---

<!-- generated:start -->
# Proof of Basic Properties of Weak-* Sequential Convergence

The record of the Lean proof of [[WeakStar-Convergence-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.weakStar_convergence_properties`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

## Theorems used in the proof

- [[WeakStar-Limit-Bounded]]
- [[WeakStar-Norm-LSC]]
- [[WeakStar-Strong-Pairing]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `SMulCommClass.symm`
- Mathlib.Order (1): `Filter.Tendsto.comp`
- Mathlib.Topology (3): `Continuous.tendsto`, `WeakBilin.eval_continuous`, `tendsto_iff_forall_eval_tendsto_topDualPairing`

The proof also uses 77 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
