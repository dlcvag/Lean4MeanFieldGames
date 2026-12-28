---
note: "Bounded-Inverse-Iff-Adjoint-Bounded-Inverse"
lean_digest: "sha256:89e199afeb0bb142ea4b82d28de7b10936251ac09b5af47654162aa4ac3b22ce"
---

<!-- generated:start -->
# Proof of Bounded Invertibility of an Operator and Its Banach Adjoint

The record of the Lean proof of [[Bounded-Inverse-Iff-Adjoint-Bounded-Inverse]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse`, in `AnalysisBase.FunctionalAnalysis.AdjointComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

## Theorems used in the proof

- [[Second-Adjoint-Extends-Operator]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `LinearEquiv.apply_symm_apply`, `LinearEquiv.symm_apply_apply`, `algebraMap.coe_zero`, `map_sub`, `map_zero`, `sub_eq_zero`, `sub_self`, `zero_apply`
- Mathlib.Analysis (7): `ContinuousLinearMap.le_opNorm`, `LinearIsometry.norm_map`, `dist_eq_norm`, `exists_dual_vector`, `norm_le_zero_iff`, `norm_ne_zero_iff`, `norm_zero`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `Submodule.Quotient.mk_eq_zero`
- Mathlib.Topology (7): `AntilipschitzWith.isClosed_range`, `AntilipschitzWith.of_le_mul_dist`, `ContinuousLinearMap.comp_assoc`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.id_comp`, `ContinuousLinearMap.uniformContinuous`

The proof also uses 160 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
