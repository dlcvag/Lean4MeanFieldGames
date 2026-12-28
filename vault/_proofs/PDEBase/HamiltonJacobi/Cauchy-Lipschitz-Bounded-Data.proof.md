---
note: "Cauchy-Lipschitz-Bounded-Data"
lean_digest: "sha256:cce4c363879a34a40eaf9e7dfc2f2bf82a954a1f98c2c203fde1b138ec21a1c9"
---

<!-- generated:start -->
# Proof of Lipschitz regularity and uniqueness for the Cauchy problem with smooth bounded data

The record of the Lean proof of [[Cauchy-Lipschitz-Bounded-Data]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cauchy_barriers_of_comparison`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`
- `PDEBase.HamiltonJacobi.cauchy_lipschitz_of_bounded_C1_data`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`
- `PDEBase.HamiltonJacobi.cauchy_unique_of_bounded_uc`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Viscosity-Comparison-Cauchy]]
- [[Cauchy-Lipschitz-Estimates]]
- [[Classical-Solution-Is-Viscosity-Solution]]
- [[Viscosity-Uniqueness-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_zero`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_mul`, `neg_neg_of_pos`, `one_ne_zero`, `smul_apply`, `sub_eq_add_neg`, `zero_add`
- Mathlib.Analysis (21): `ContDiff.add`, `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.mul`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_add`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `Real.norm_eq_abs`, `coe_nnnorm`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `hasDerivAt_const`, `hasDerivAt_id`, `isBounded_iff_forall_norm_le`, `lipschitzWith_of_nnnorm_fderiv_le`, `norm_add_le`
- Mathlib.Basic (2): `NNReal.coe_le_coe`, `Real.le_coe_toNNReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (3): `LE.le.trans`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (7): `ContinuousLinearMap.uniformContinuous`, `LipschitzWith.uniformContinuous`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.uniformContinuousOn`, `isOpen_Ioo`, `uniformContinuous_snd`

The proof also uses 237 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
