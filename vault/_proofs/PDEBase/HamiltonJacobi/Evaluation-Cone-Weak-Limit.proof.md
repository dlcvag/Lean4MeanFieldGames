---
note: "Evaluation-Cone-Weak-Limit"
lean_digest: "sha256:51b77e86aa7e2669906b44c690e44fc347f1831bc5fc0860bbce324d39d3bdf3"
---

<!-- generated:start -->
# Proof of Weak limits of functionals nonnegative on the discounted evaluation cones are nonnegative on the cell cone

The record of the Lean proof of [[Evaluation-Cone-Weak-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_weak_limit`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Cost-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Evaluation-Cones]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Submodule.add_mem`, `add_zero`, `map_add`, `map_sub`, `mul_one`, `zero_add`
- Mathlib.Analysis (1): `Continuous.inner`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `LT.lt.le`, `csSup_le`, `le_csSup`, `le_of_not_gt`
- Mathlib.Topology (18): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousOn.comp`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `IsCompact.bddAbove`, `IsCompact.image_of_continuousOn`, `Metric.mem_closedBall_self`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `ge_of_tendsto`

The proof also uses 204 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
