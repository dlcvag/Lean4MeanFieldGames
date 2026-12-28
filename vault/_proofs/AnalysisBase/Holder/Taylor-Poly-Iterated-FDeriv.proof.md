---
note: "Taylor-Poly-Iterated-FDeriv"
lean_digest: "sha256:48a6acaa24efc80150225cb9bbfef86356d141bc74f7688a633d4b3c1ae4fbe1"
---

<!-- generated:start -->
# Proof of Derivatives and jets of the Taylor polynomial

The record of the Lean proof of [[Taylor-Poly-Iterated-FDeriv]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.contDiff_taylorPoly`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedFDeriv_taylorPoly_eq_zero`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedFDeriv_taylorPoly_succ`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedFDeriv_taylorPoly_const`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedFDeriv_taylorPoly_const_diag`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.iteratedFDeriv_taylorPoly_diag`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.taylorPoly_self`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.taylorPoly_add_smul`, in `AnalysisBase.Holder.TaylorJets`

## Prerequisites

### Used in the statement

- [[Taylor-Poly]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Iterated-Deriv-Comp-Add-Smul]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `CharP.cast_eq_zero`, `Finset.prod_const`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `add_sub_cancel_left`, `add_zero`, `inv_mul_cancel₀`, `map_sub`, `one_smul`, `smul_smul`, `smul_zero`, `zero_apply`, `zero_smul`
- Mathlib.Analysis (25): `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.contDiffAt`, `ContDiff.differentiable_iteratedFDeriv`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.mul`, `ContDiffAt.pow`, `ContDiffAt.smul_const`, `ContinuousLinearMap.iteratedFDeriv_comp_right`, `ContinuousMultilinearMap.contDiff`, `ContinuousMultilinearMap.norm_iteratedFDeriv_le`, `contDiffAt_const`, `contDiffAt_id`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `is_const_of_fderiv_eq_zero`, `iteratedDeriv_const_mul`, `iteratedDeriv_fun_pow_zero`, `iteratedDeriv_fun_sum`, `iteratedDeriv_smul_const`, `iteratedFDeriv_comp_sub`, `iteratedFDeriv_const_smul_apply'`, `iteratedFDeriv_fun_sum_apply`
- Mathlib.Data (6): `Fin.cons_zero`, `Fin.tail_cons`, `Finset.mem_range`, `Fintype.card_fin`, `Nat.descFactorial_eq_zero_iff_lt`, `Nat.factorial_ne_zero`
- Mathlib.Order (2): `le_rfl`, `lt_of_lt_of_le`
- Mathlib.Topology (3): `ContinuousLinearMap.ext`, `ContinuousMultilinearMap.ext`, `ContinuousMultilinearMap.map_smul_univ`

The proof also uses 185 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
