---
note: "Stampacchia-Complex"
lean_digest: "sha256:7b03a47a74f2249b7ae436df5976ac2c7e229f5055a6983a633bfe0dbf4043aa"
---

<!-- generated:start -->
# Proof of Complex Stampacchia theorem

The record of the Lean proof of [[Stampacchia-Complex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.existsUnique_complex_stampacchia`, in `AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Stampacchia]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `AddHom.mk.congr_simp`, `LinearMap.ext`, `LinearMap.mk.congr_simp`, `Real.ringHom_apply`, `add_apply`, `map_add`, `map_sub`, `mul_assoc`, `smul_apply`, `sq`, `sub_zero`
- Mathlib.Analysis (4): `Complex.abs_re_le_norm`, `ContinuousLinearMap.le_opNorm₂`, `RCLike.real_smul_eq_coe_smul`, `Real.norm_eq_abs`
- Mathlib.Basic (2): `Complex.conj_ofReal`, `Complex.mul_re`
- Mathlib.GroupTheory (1): `map_smul`

The proof also uses 157 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
