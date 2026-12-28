---
note: "WeakStar-Hyperplane-Closed-Iff"
lean_digest: "sha256:1bda38142e545b7c56a3edad83dafbd83d73441319d9238ecbedd03e3e1e4e53"
---

<!-- generated:start -->
# Proof of Characterization of Weak-* Closed Hyperplanes in the Dual

The record of the Lean proof of [[WeakStar-Hyperplane-Closed-Iff]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `LinearMap.ext`, `LinearMap.mem_ker`, `div_mul_cancel₀`, `map_add`, `map_sub`, `map_zero`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `LinearMap.dualEmbedding_surjective`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Topology (7): `Continuous.add`, `Continuous.sub`, `IsClosed.preimage`, `LinearMap.continuous_iff_isClosed_ker`, `WeakDual.eval_continuous`, `continuous_const`, `continuous_id`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
