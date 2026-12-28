---
note: "Static-Viscosity-Supersolution-Stability"
lean_digest: "sha256:3fe723b64960f7b24cb0c67126251f65d575a46a802d684457ccb3e69666441b"
---

<!-- generated:start -->
# Proof of Stability of static viscosity supersolutions under locally uniform limits

The record of the Lean proof of [[Static-Viscosity-Supersolution-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Static-Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Superdifferential-Within]]
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Viscosity-Reflection]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Strict-Extrema-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `one_ne_zero`, `sub_zero`
- Mathlib.Analysis (3): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `LinearIsometryEquiv.continuous`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (8): `Filter.Eventually.mono`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `StrictMono.tendsto_atTop`, `le_of_not_gt`
- Mathlib.Topology (23): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_neg`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousAt.tendsto`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.neg`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.tendstoLocallyUniformly_iff`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `continuous_id'`, `dist_neg_neg`, `isOpen_univ`, `le_of_tendsto`

The proof also uses 188 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
