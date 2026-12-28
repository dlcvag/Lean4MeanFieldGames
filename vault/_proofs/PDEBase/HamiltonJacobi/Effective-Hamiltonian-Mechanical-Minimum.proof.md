---
note: "Effective-Hamiltonian-Mechanical-Minimum"
lean_digest: "sha256:4727e05a76d947eb7c20be968e0af75754468b3487874af2e353cd4911610b92"
---

<!-- generated:start -->
# Proof of Minimum of the effective Hamiltonian of a mechanical Hamiltonian

The record of the Lean proof of [[Effective-Hamiltonian-Mechanical-Minimum]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Inf-Sup]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Effective-Hamiltonian-Convex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_lt`, `abs_nonneg`, `add_mul`, `add_zero`, `le_abs_self`, `le_of_forall_pos_le_add`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_neg_of_pos`, `one_div`, `one_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_nonpos`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (12): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ConvexOn.pow`, `Real.norm_eq_abs`, `contDiff_const`, `continuous_norm`, `convexOn_univ_norm`, `convex_univ`, `gradient_fun_const'`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_zero`
- Mathlib.Data (6): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (3): `MeasureTheory.ae_iff`, `MeasureTheory.measure_mono_null`, `Metric.measure_ball_pos`
- Mathlib.Order (8): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne'`, `le_antisymm`, `le_of_not_gt`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (17): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.isBounded`, `Metric.continuousAt_iff`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_univ`

The proof also uses 328 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
