---
note: "Effective-Hamiltonian-Split-No-Flat-Part"
lean_digest: "sha256:7c83845446c288cf658ea7a671b7e17ccdaef9e04f989aa2c0d7ba6c0920ced5"
---

<!-- generated:start -->
# Proof of Effective Hamiltonian for a potential depending on one variable: splitting formula and no flat part

The record of the Lean proof of [[Effective-Hamiltonian-Split-No-Flat-Part]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_fst`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`
- `PDEBase.HamiltonJacobi.not_hasFlatPartAtMin_half_sq_sub_fst`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`
- `PDEBase.HamiltonJacobi.not_trap_half_sq_sub_fst`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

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
- [[Flat-Part-At-Minimum]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Mechanical-Minimum]]
- [[Effective-Hamiltonian-Flat-Part]]
- [[Effective-Hamiltonian-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Fin.sum_univ_one`, `Fin.sum_univ_two`, `Finset.sum_eq_single`, `Real.ringHom_apply`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_pos`, `abs_one`, `add_sub_cancel_left`, `add_zero`, `half_pos`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_mul`, `neg_smul`, `neg_zero`, `one_div`, `one_mul`, `sq_abs`, `sq_eq_zero_iff`, `sq_nonneg`, `sub_eq_zero_of_eq`, `zero_add`, `zero_pow`
- Mathlib.Analysis (15): `EuclideanSpace.inner_single_left`, `EuclideanSpace.inner_single_right`, `EuclideanSpace.norm_sq_eq`, `PiLp.continuous_apply`, `PiLp.ext`, `PiLp.norm_apply_le`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `inner_smul_right`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Data (5): `Finset.mem_univ`, `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`
- Mathlib.Order (10): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans_lt`, `LT.lt.le`, `isMinOn_univ_iff`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.smul`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `Metric.eventually_nhds_iff`, `Metric.isOpen_iff`, `Metric.mem_ball`, `continuous_const`, `interior_subset`, `isOpen_interior`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 361 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
