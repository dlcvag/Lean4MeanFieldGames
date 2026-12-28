---
note: "Quasi-Periodic-Hamiltonian-Example"
lean_digest: "sha256:6833b3bb1ba6ebdb8eb6d755a8b02ab59f6b93defefb6c96572acfb7c32750df"
---

<!-- generated:start -->
# Proof of A quasi-periodic Hamiltonian in one dimension

The record of the Lean proof of [[Quasi-Periodic-Hamiltonian-Example]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicInSpace`, in `PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`
- `PDEBase.HamiltonJacobi.example_quasiperiodic_coercive`, in `PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`

## Prerequisites

### Used in the statement

- [[Almost-Periodic-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Almost-Periodic-Function]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

## Theorems used in the proof

- [[Periodic-Functions-Almost-Periodic]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Right.add_pos_of_nonneg_of_pos`, `add_halves`, `add_le_add`, `add_lt_add`, `div_lt_div_iff₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `exists_nat_gt`, `half_pos`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `two_mul`, `zero_lt_one`, `zero_lt_two`
- Mathlib.Analysis (11): `IsCompact.exists_bound_of_continuousOn`, `Real.abs_cos_le_one`, `Real.continuous_cos`, `Real.cos_add_int_mul_two_pi`, `Real.lipschitzWith_cos`, `Real.neg_one_le_cos`, `Real.sqrt_pos`, `Real.two_pi_pos`, `continuous_norm`, `dist_le_norm_add_norm`, `norm_nonneg`
- Mathlib.Basic (2): `ENNReal.coe_one`, `ENNReal.ofReal_le_ofReal`
- Mathlib.Data (4): `Nat.cast_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LT.lt.le`, `StrictMono.comp`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `le_ciInf`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `ne_of_gt`, `strictMono_id`
- Mathlib.Topology (44): `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.dist_coe_le_dist`, `BoundedContinuousFunction.dist_le`, `BoundedContinuousFunction.ext`, `BoundedContinuousFunction.norm_coe_le_norm`, `CompactSpace.uniformContinuous_of_continuous`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `ContinuousLinearMap.uniformContinuous`, `Filter.Tendsto.add`, `Filter.Tendsto.neg`, `IsClosed.mem_of_tendsto`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.tendsto_subseq`, `LipschitzWith.continuous`, `LipschitzWith.uniformContinuous`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.neg`, `UniformContinuous.sub`, `closure_minimal`, `continuous_const`, `continuous_fst`, `continuous_snd`, `continuous_subtype_val`, `dist_comm`, `dist_nonneg`, `dist_triangle`, `edist_dist`, `isClosed_closure`, `isCompact_iff_compactSpace`, `isCompact_iff_isSeqCompact`, `subset_closure`, `tendsto_const_nhds`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 354 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
