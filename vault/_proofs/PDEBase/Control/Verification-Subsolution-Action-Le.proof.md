---
note: "Verification-Subsolution-Action-Le"
lean_digest: "sha256:f2994d3d9bce324e68c65ec8567bd39d5f35f5ec733fba3d4580dc985dc904ee"
---

<!-- generated:start -->
# Proof of Subsolution lower bound in the verification theorem

The record of the Lean proof of [[Verification-Subsolution-Action-Le]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.verification_subsolution_action_le`, in `PDEBase.Control.Verification`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `add_zero`, `zero_add`
- Mathlib.Analysis (25): `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.prodMk`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq`, `PiLp.ext`, `UniqueDiffOn.prod`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `inner_gradient_left`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (5): `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.neg`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`
- Mathlib.Order (4): `Set.Icc_subset_Icc_left`, `Set.Ioo_subset_Icc_self`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (7): `ContinuousLinearMap.map_add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.prodMk`, `Icc_mem_nhds`, `continuousOn_const`, `continuousOn_id`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
