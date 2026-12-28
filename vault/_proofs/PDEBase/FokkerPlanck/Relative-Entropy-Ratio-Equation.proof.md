---
note: "Relative-Entropy-Ratio-Equation"
lean_digest: "sha256:7b419e79a6e73f2905ae24fe23cfbdd78e1888df06ecfa0d054ba5bbbcf9cbb6"
---

<!-- generated:start -->
# Proof of Equation for the ratio of two Fokker–Planck solutions

The record of the Lean proof of [[Relative-Entropy-Ratio-Equation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.relativeEntropy_theta_pde`, in `PDEBase.FokkerPlanck.RelativeEntropy`
- `PDEBase.FokkerPlanck.relativeEntropy_phi_theta_pde`, in `PDEBase.FokkerPlanck.RelativeEntropy`
- `PDEBase.FokkerPlanck.relativeEntropy_theta_rpow_pde`, in `PDEBase.FokkerPlanck.RelativeEntropy`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `add_apply`, `add_comm`, `div_one`, `mul_comm`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (36): `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.prodMk`, `ContDiffAt.comp`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.comp`, `ContDiffOn.differentiableOn`, `ContDiffOn.of_le`, `ContinuousLinearMap.contDiff`, `Differentiable.mul`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.mul`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp_hasDerivWithinAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.mul`, `HasFDerivAt.fderiv`, `Real.contDiffAt_rpow_const_of_ne`, `Real.hasDerivAt_rpow_const`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `derivWithin_congr`, `fderiv_fun_add`, `fderiv_fun_mul`, `uniqueDiffOn_Icc`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`
- Mathlib.Topology (1): `Ioi_mem_nhds`

The proof also uses 342 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
