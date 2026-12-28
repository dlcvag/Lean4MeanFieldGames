---
note: "Classical-Solution-Is-Viscosity-Solution"
lean_digest: "sha256:6bd2e7cd8ff5137f54aab5c245830e314dde017725778639affc95bc6c845572"
---

<!-- generated:start -->
# Proof of Classical solutions are viscosity solutions

The record of the Lean proof of [[Classical-Solution-Is-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_of_classical`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.isViscositySolution_of_classical`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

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

- Mathlib.Algebra (2): `one_ne_zero`, `sub_eq_zero`
- Mathlib.Analysis (15): `ContDiff.differentiable`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `IsLocalMax.fderiv_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Order (2): `Eq.ge`, `Eq.le`
- Mathlib.Topology (7): `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `isOpen_univ`

The proof also uses 127 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
