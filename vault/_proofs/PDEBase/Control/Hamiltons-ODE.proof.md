---
note: "Hamiltons-ODE"
lean_digest: "sha256:052df9631018e5419a1caf05661e2297d759ebbdb073a50fc5e5cc7ef3c09490"
---

<!-- generated:start -->
# Proof of Hamilton's ordinary differential equations

The record of the Lean proof of [[Hamiltons-ODE]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.hamiltons_ode`, in `PDEBase.Control.EulerLagrange`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `RingHom.id_apply`, `add_zero`, `map_add`, `map_neg`, `mul_comm`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `sub_eq_neg_add`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (41): `ContDiff.comp`, `ContDiff.comp_contDiffOn`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.derivWithin`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.opNorm_comp_le`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.inner`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasGradientAt.gradient`, `LinearIsometryEquiv.norm_map`, `derivWithin_of_mem_nhds`, `gradient.congr_simp`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_gradient_left`, `inner_zero_right`, `real_inner_comm`, `toDual_gradient`, `uniqueDiffOn_Icc`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (3): `intervalIntegrable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_zero`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.Ioo_subset_Icc_self`, `le_total`, `lt_of_le_of_lt`, `lt_of_lt_of_le`
- Mathlib.Topology (8): `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.map_add`, `ContinuousLinearMap.smul_comp`, `Icc_mem_nhds`, `IsOpen.mem_nhds`, `isOpen_Ioo`

The proof also uses 263 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
