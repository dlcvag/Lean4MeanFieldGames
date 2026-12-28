---
note: "Initial-Solution-Game-Representation"
lean_digest: "sha256:73a51b048364cd034ea7de0f58934924666fa067cf419c53a029a9dfccff6671"
---

<!-- generated:start -->
# Proof of A Lipschitz solution of an initial value problem is the lower value of a game

The record of the Lean proof of [[Initial-Solution-Game-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue`, in `PDEBase.HamiltonJacobi.GameRepresentation`

## Prerequisites

### Used in the statement

- [[Differential-Game-Trajectory-Payoff]]
- [[Non-Anticipating-Strategy]]
- [[Differential-Game-Values]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Terminal-Viscosity-Solution]]

## Theorems used in the proof

- [[Terminal-Solution-Game-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `abs_neg`, `abs_sub_comm`, `map_neg`, `neg_apply`, `neg_neg`, `neg_sub_neg`, `neg_zero`, `one_ne_zero`, `sub_self`, `sub_sub_cancel`, `zero_sub`
- Mathlib.Analysis (17): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.prodMk`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `PiLp.ext`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_snd`
- Mathlib.Data (3): `Nat.cast_zero`, `Prod.mk.eta`, `Set.mem_univ`
- Mathlib.Order (6): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.mem_Ioo`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (21): `Bornology.IsBounded.subset`, `Continuous.continuousAt`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `UniformContinuous.continuous`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `isOpen_Ioo`, `isOpen_univ`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 247 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
