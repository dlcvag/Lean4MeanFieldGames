---
note: "Lax-Milgram-Energy-Minimizer"
lean_digest: "sha256:b0c19c5ceb900c26baad667612030ce000885bbbcf5c9498e3a327efd1dbbbaa"
---

<!-- generated:start -->
# Proof of Symmetric Lax–Milgram energy minimization

The record of the Lean proof of [[Lax-Milgram-Energy-Minimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer`, in `AnalysisBase.FunctionalAnalysis.HilbertProjection`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `map_sub`, `mul_eq_zero`, `mul_nonneg`, `mul_self_eq_zero`, `neg_eq_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (5): `InnerProductSpace.toDual_symm_apply`, `IsCoercive.continuousLinearEquivOfBilin_apply`, `IsCoercive.unique_continuousLinearEquivOfBilin`, `norm_eq_zero`, `norm_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (3): `le_of_lt`, `le_of_not_gt`, `le_trans`
- Mathlib.Topology (2): `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.injective`

The proof also uses 215 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
