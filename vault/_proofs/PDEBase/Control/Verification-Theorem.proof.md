---
note: "Verification-Theorem"
lean_digest: "sha256:b6a9ee647628e09d19ed79e763f7957b973e349b041e7143636a5d5857e41da5"
---

<!-- generated:start -->
# Proof of Classical verification theorem for deterministic optimal control

The record of the Lean proof of [[Verification-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.verification_theorem`, in `PDEBase.Control.Verification`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Legendre-Maximizer-Eq-Neg-Gradient]]
- [[Verification-Subsolution-Action-Le]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_zero`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (26): `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.prodMk`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq`, `PiLp.ext`, `UniqueDiffOn.prod`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `inner_gradient_left`, `inner_neg_right`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (4): `ContinuousOn.intervalIntegrable_of_Icc`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_neg`
- Mathlib.Order (7): `IsLeast.csInf_eq`, `Set.Icc_subset_Icc_left`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `le_of_eq`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (7): `ContinuousLinearMap.map_add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.prodMk`, `Icc_mem_nhds`, `continuousOn_const`, `continuousOn_id`

The proof also uses 248 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
