---
note: "Viscosity-Strict-Test-Equivalence"
lean_digest: "sha256:d6072f095b73369d48e6e65e2558e7b7627b9dd342582bf1f610b10544cf3736"
---

<!-- generated:start -->
# Proof of Strict-touching form of the time-dependent viscosity definition

The record of the Lean proof of [[Viscosity-Strict-Test-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_strictLocalMax`, in `PDEBase.HamiltonJacobi.ViscosityStrictTest`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_strictLocalMin`, in `PDEBase.HamiltonJacobi.ViscosityStrictTest`
- `PDEBase.HamiltonJacobi.isViscositySolution_iff_strictLocal`, in `PDEBase.HamiltonJacobi.ViscosityStrictTest`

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

- Mathlib.Algebra (21): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `add_pos_of_pos_of_nonneg`, `add_zero`, `even_two_mul`, `map_zero`, `neg_eq_zero`, `nsmul_zero`, `one_ne_zero`, `pow_ne_zero`, `pow_one`, `pow_pos`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_ne_zero_of_ne`, `sub_self`, `sub_zero`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (22): `ContDiff.add`, `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.mem_singleton_iff`, `Set.mem_univ`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_refl`, `lt_of_le_of_ne'`, `lt_of_not_ge`
- Mathlib.Topology (12): `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.zero_comp`, `IsLocalMax.eq_1`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.eq_1`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `eventually_nhdsWithin_iff`, `isOpen_univ`

The proof also uses 298 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
