---
note: "Periodic-Convex-Uniform-Superlinearity"
lean_digest: "sha256:0e6a54bcceb33b951289ad6689aa5f0789d70903a1afce9dd1755fc23a0abb65"
---

<!-- generated:start -->
# Proof of Pointwise superlinearity of a periodic convex Hamiltonian is uniform

The record of the Lean proof of [[Periodic-Convex-Uniform-Superlinearity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Finset.single_le_sum`, `Finset.sum_nonneg`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_pos`, `div_le_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `le_div_iff₀`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `smul_zero`, `sub_add_cancel`, `sub_nonneg`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (4): `dist_zero_right`, `isBounded_iff_forall_norm_le`, `norm_smul`, `norm_zero`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.mk_mem_prod`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (16): `Eq.ge`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.mem_of_superset`, `Filter.tendsto_atTop`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iUnion`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `IsCompact.elim_finite_subcover`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `Metric.mem_sphere`, `continuous_const`, `continuous_fst`, `generalized_tube_lemma`, `isCompact_singleton`, `isCompact_sphere`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_iff_mem_nhds`

The proof also uses 307 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
