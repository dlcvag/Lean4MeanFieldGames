---
note: "Viscosity-Solution-Translation-Invariance"
lean_digest: "sha256:0c9460fdbc5eb8185358e30c452e0b1634b469ea3d7b80b1e30bb2638024996a"
---

<!-- generated:start -->
# Proof of Time-translation and constant-shift invariance of viscosity solutions

The record of the Lean proof of [[Viscosity-Solution-Translation-Invariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySolution_timeShift`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`
- `PDEBase.HamiltonJacobi.isViscositySolution_add_const`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_sub_cancel_right`, `one_ne_zero`, `sub_add_cancel`
- Mathlib.Analysis (17): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.prodMk`, `ContDiff.sub`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub_const`, `PiLp.ext`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `hasFDerivAt_fst`, `hasFDerivAt_snd`
- Mathlib.Data (3): `Nat.cast_zero`, `Prod.mk.eta`, `Set.mem_univ`
- Mathlib.Order (5): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (22): `Continuous.continuousAt`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.fst_prod_snd`, `ContinuousLinearMap.id_comp`, `ContinuousLinearMap.prod_ext`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isOpen_Ioo`, `isOpen_univ`

The proof also uses 192 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
