---
note: "Spectral-Mapping-Eigenvalues"
lean_digest: "sha256:36d7f349792ab61b4675052199dc2007d496e1726d0f5733c4957c898715b8e2"
---

<!-- generated:start -->
# Proof of Polynomial spectral mapping for eigenvalues over C

The record of the Lean proof of [[Spectral-Mapping-Eigenvalues]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.eigenvalues_aeval_eq`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Algebra.algebraMap_eq_smul_one`, `FunLike.coe_one_eq_id`, `FunLike.coe_smul`, `FunLike.coe_sub`, `Multiset.prod_cons`, `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C`, `Polynomial.aeval_C`, `Polynomial.aeval_X`, `Polynomial.aeval_sub`, `Polynomial.eval_C`, `Polynomial.eval_X`, `Polynomial.eval_add`, `Polynomial.eval_mul`, `Polynomial.eval_pow`, `Polynomial.eval_sub`, `Polynomial.induction_on`, `Polynomial.leadingCoeff_ne_zero`, `Polynomial.mem_roots`, `Polynomial.natDegree_sub_C`, `add_apply`, `add_smul`, `injective_iff_map_eq_zero`, `map_add`, `map_mul`, `map_one`, `map_sub`, `map_zero`, `one_apply_eq_self`, `one_mul`, `smul_apply`, `smul_eq_zero`, `smul_mul_assoc`, `smul_smul`, `sub_apply`, `sub_eq_zero`, `sub_self`
- Mathlib.Data (5): `Multiset.induction_on`, `Multiset.map_cons`, `Multiset.mem_cons_of_mem`, `Multiset.mem_cons_self`, `Set.ext`
- Mathlib.FieldTheory (1): `IsAlgClosed.card_roots_eq_natDegree`
- Mathlib.GroupTheory (1): `map_smul`

The proof also uses 227 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
