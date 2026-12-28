---
note: "Touching-By-C1-Function-Open"
lean_digest: "sha256:a3901c7855b06c7c5a16727f8e989498a79f5995cac6414607867ce48d2c02a7"
---

<!-- generated:start -->
# Proof of Touching a differentiable continuous function by C1 functions on an open set

The record of the Lean proof of [[Touching-By-C1-Function-Open]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above_of_isOpen`, in `PDEBase.HamiltonJacobi.TouchingOpen`
- `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_strict_of_isOpen`, in `PDEBase.HamiltonJacobi.TouchingOpen`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]
- [[Frechet-Differentials-Touching]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_sub_cancel`, `add_zero`, `map_neg`, `map_zero`, `neg_neg`, `nsmul_zero`, `one_ne_zero`, `sq_pos_of_pos`, `sub_ne_zero`, `sub_self`, `sub_zero`, `zero_pow`
- Mathlib.Analysis (22): `ContDiff.add`, `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.neg`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `contDiff_const`, `contDiff_id`, `contDiff_norm_sq`, `fderiv_fun_neg`, `hasFDerivAt_const`, `hasFDerivAt_id`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_singleton`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `lt_of_not_ge`
- Mathlib.Topology (4): `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousOn.neg`, `eventually_nhdsWithin_iff`

The proof also uses 253 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
