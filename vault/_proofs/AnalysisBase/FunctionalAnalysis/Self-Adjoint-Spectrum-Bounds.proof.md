---
note: "Self-Adjoint-Spectrum-Bounds"
lean_digest: "sha256:8ffbffacce8842fe9ee9a271b07040b6ec886b3e57d7fa4d027f373362bafe4f"
---

<!-- generated:start -->
# Proof of Spectrum Bounds and Norm of a Bounded Self-Adjoint Operator

The record of the Lean proof of [[Self-Adjoint-Spectrum-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (40): `Algebra.algebraMap_eq_smul_one`, `Algebra.algebraMap_self`, `IsSelfAdjoint.neg`, `IsUnit.neg`, `RingHom.id_apply`, `abs_le`, `abs_neg`, `abs_of_nonneg`, `abs_zero`, `add_zero`, `div_one`, `inv_mul_cancel₀`, `inv_ne_zero`, `le_abs_self`, `le_of_abs_le`, `map_neg`, `map_sub`, `mul_div_cancel_right₀`, `neg_apply`, `neg_eq_zero`, `neg_le`, `neg_le_abs`, `neg_le_neg_iff`, `neg_le_of_abs_le`, `neg_zero`, `one_apply_eq_self`, `one_pow`, `pow_ne_zero`, `smul_apply`, `spectrum.mem_iff`, `spectrum.mem_resolventSet_iff`, `spectrum.notMem_iff`, `sub_apply`, `sub_div`, `sub_eq_zero_of_eq`, `sub_le_iff_le_add`, `sub_le_sub_right`, `sub_nonneg`, `sub_zero`, `zero_add`
- Mathlib.Analysis (22): `ContinuousLinearMap.bddAbove_rayleighQuotient`, `ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`, `ContinuousLinearMap.rayleighQuotient_apply_zero`, `ContinuousLinearMap.rayleighQuotient_le_norm`, `ContinuousLinearMap.rayleighQuotient_le_of_norm_mem_resolventSet`, `ContinuousLinearMap.rayleigh_smul`, `IsSelfAdjoint.isSymmetric`, `LinearMap.IsSymmetric.apply_clm`, `Real.norm_eq_abs`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_eq_of_mem_sphere`, `norm_inv`, `norm_ne_zero_iff`, `norm_norm`, `norm_smul`, `norm_zero`, `real_inner_self_eq_norm_sq`, `spectrum.norm_le_norm_of_mem`
- Mathlib.Basic (1): `exists_ne`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (11): `LE.le.trans`, `ciInf_le`, `ciInf_le_ciSup`, `ciSup_le`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `max_le`

The proof also uses 283 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
