---
note: "Convex-Coercive-Minimizer-Exists"
lean_digest: "sha256:fe45198305493101403502f0cc5f379724948df05e1e1b72608dc86600626456"
---

<!-- generated:start -->
# Proof of Existence of a Minimizer for Coercive Lower Semicontinuous Convex Functionals

The record of the Lean proof of [[Convex-Coercive-Minimizer-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Closed-Convex-Bounded-Weakly-Compact]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `Convex.toWeakSpace_closure`, `convex_empty`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_univ`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_ofPred`, `Set.mem_preimage`
- Mathlib.Order (15): `Eq.le`, `Filter.Eventually.eq_1`, `Filter.mem_inf_principal`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.not_ge`, `Set.Iic_top`, `Set.mem_Iic`, `inf_comm`, `le_bot_iff`, `min_cases`, `min_le_left`, `min_le_right`, `not_le`
- Mathlib.Topology (7): `Ioi_mem_nhds`, `IsClosed.closure_eq`, `IsClosed.inter`, `LowerSemicontinuousOn.exists_isMinOn`, `isClosed_closure`, `isClosed_empty`, `lowerSemicontinuousOn_iff_preimage_Iic`

The proof also uses 196 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
