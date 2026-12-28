---
note: "Viscosity-Solution-Stability"
lean_digest: "sha256:66f857a17556c65514dca6727a615c83322a6db72b8538014db3d07a462464b6"
---

<!-- generated:start -->
# Proof of Stability of viscosity solutions under locally uniform convergence

The record of the Lean proof of [[Viscosity-Solution-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.ViscosityStability`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.ViscosityStability`
- `PDEBase.HamiltonJacobi.isViscositySolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.ViscosityStability`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Strict-Extrema-Stability-Space-Time]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `add_zero`, `half_pos`, `map_zero`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `nsmul_zero`, `one_ne_zero`, `pow_one`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_self`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (22): `ContDiff.add`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.norm_sq`, `ContDiff.pow`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub_const`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `fderiv_neg`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `StrictMono.tendsto_atTop`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (30): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.preimage_mem_nhds`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.neg`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.tendstoLocallyUniformlyOn_iff`, `Metric.tendstoLocallyUniformly_iff`, `Metric.tendsto_atTop`, `Metric.tendsto_nhds`, `continuous_fst`, `continuous_snd`, `dist_comm`, `dist_neg_neg`, `dist_triangle`, `eventually_nhdsWithin_iff`, `isOpen_univ`, `le_of_tendsto`

The proof also uses 350 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
