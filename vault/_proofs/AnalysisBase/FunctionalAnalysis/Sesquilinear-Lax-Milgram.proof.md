---
note: "Sesquilinear-Lax-Milgram"
lean_digest: "sha256:c0f873b5bed8f6f364639bfdf19fc4dfc2f846c64bbef5175cf00da1cd91d39e"
---

<!-- generated:start -->
# Proof of Sesquilinear Lax–Milgram Theorem

The record of the Lean proof of [[Sesquilinear-Lax-Milgram]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lax-Milgram-Complex-Coercive-Modulus]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `AddHom.mk.congr_simp`, `LinearMap.mk.congr_simp`, `RingHom.id_apply`, `add_apply`, `map_add`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `smul_apply`, `starRingEnd_self_apply`
- Mathlib.Analysis (8): `ContinuousLinearMap.isUnit_iff_bijective`, `ContinuousLinearMap.le_opNorm`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.norm_map`, `LinearMap.mkContinuous.congr_simp`, `LinearMap.mkContinuous_norm_le`, `ext_inner_right`, `norm_nonneg`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (1): `LT.lt.le`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 136 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
