---
note: "Almost-Periodic-Effective-Hamiltonian-AE-Formula"
lean_digest: "sha256:cdfb403cf0d827f23449e17c39bfce38a27743c53b8cd75c1e1cb01d801d6264"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian as an infimum over almost-everywhere subsolutions, convex case

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-AE-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Almost-Periodic-Approximate-Corrector]]
- [[Almost-Periodic-Hamiltonian]]
- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]
- [[Convex-Subsolution-Ae-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `abs_le`, `add_mul`, `add_smul`, `le_abs_self`, `le_of_forall_pos_le_add`, `neg_abs_le`, `one_mul`, `one_pos`, `one_smul`, `smul_add`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (4): `convex_univ`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Order (10): `Filter.mp_mem`, `Filter.univ_mem'`, `IsGLB.exists_between`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`
- Mathlib.Topology (14): `BoundedContinuousFunction.norm_coe_le_norm`, `LipschitzWith.uniformContinuous`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 234 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
