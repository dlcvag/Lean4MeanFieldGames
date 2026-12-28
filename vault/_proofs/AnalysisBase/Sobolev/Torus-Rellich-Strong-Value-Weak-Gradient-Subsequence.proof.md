---
note: "Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence"
lean_digest: "sha256:16118ebda9b48fc35e51075cb723c7905cfc44e4ab1f1c1fe4b729ec7b484568"
---

<!-- generated:start -->
# Proof of Strong value and weak gradient subsequences on the torus

The record of the Lean proof of [[Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_rellich_subsequence_weak_gradient`, in `AnalysisBase.Sobolev.TorusRellich`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Torus-Rellich-Compactness]]
- [[Torus-Sobolev-Weak-Subsequence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `SeparatingDual.eq_iff_forall_dual_eq`
- Mathlib.Data (2): `Set.mem_image_of_mem`, `Set.mem_range_self`
- Mathlib.Order (3): `Filter.Tendsto.comp`, `StrictMono.comp`, `StrictMono.tendsto_atTop`
- Mathlib.Topology (4): `Continuous.tendsto`, `IsCompact.tendsto_subseq`, `subset_closure`, `tendsto_nhds_unique`

The proof also uses 97 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
