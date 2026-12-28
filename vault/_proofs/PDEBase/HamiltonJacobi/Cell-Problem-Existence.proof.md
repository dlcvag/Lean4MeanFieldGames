---
note: "Cell-Problem-Existence"
lean_digest: "sha256:11190898b47a4de2f26b565c82de0bd85c2de01f5201a253cc45ee2c02709578"
---

<!-- generated:start -->
# Proof of Existence and uniqueness for the cell problem

The record of the Lean proof of [[Cell-Problem-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution`, in `PDEBase.HamiltonJacobi.CellProblemExistence`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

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

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Strict-Extrema-Stability]]
- [[Static-Viscosity-Supersolution-Stability]]
- [[Cell-Constant-Uniqueness]]
- [[Discounted-Cell-Problem]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `abs_zero`, `add_zero`, `div_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_abs_le`, `neg_zero`, `one_ne_zero`, `sub_add_cancel`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (7): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `LinearIsometryEquiv.continuous`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.mem_univ`
- Mathlib.Order (12): `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_of_not_gt`
- Mathlib.Topology (59): `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Filter.Tendsto.dist`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.comp`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.subtype_val`, `LipschitzWith.uniformEquicontinuous`, `LipschitzWith.weaken`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_nhds`, `Real.dist_eq`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `TendstoUniformly.tendsto_at`, `UniformEquicontinuous.equicontinuous`, `continuous_abs`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `continuous_subtype_val`, `dist_comm`, `isCompact_iff_compactSpace`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto'`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`

The proof also uses 321 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
