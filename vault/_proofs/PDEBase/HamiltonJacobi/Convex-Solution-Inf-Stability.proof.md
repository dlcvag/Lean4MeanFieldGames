---
note: "Convex-Solution-Inf-Stability"
lean_digest: "sha256:cf12b1c8d25e290ee3e88c5e17d118049446265de844bfc92fd19e5048762b52"
---

<!-- generated:start -->
# Proof of Minima and infima of Lipschitz solutions of convex equations are solutions

The record of the Lean proof of [[Convex-Solution-Inf-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySolution_min_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSolutions`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iInf_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSolutions`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Solution-Subdifferential-Characterization]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Static-Viscosity-Sup-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_neg`, `abs_of_pos`, `add_zero`, `div_one`, `div_pos`, `inv_nonneg`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_le`, `neg_le_neg`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (9): `LinearIsometryEquiv.norm_map`, `LipschitzWith.ae_differentiableAt`, `Real.norm_eq_abs`, `gradient.eq_1`, `inner_neg_left`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_fderiv_le_of_lipschitz`, `norm_nonneg`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.mul_iInf_of_nonneg`, `Real.mul_iSup_of_nonneg`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_univ`
- Mathlib.MeasureTheory (1): `MeasureTheory.Measure.dense_of_ae`
- Mathlib.Order (27): `Filter.Ici_mem_atTop`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `ciInf_le`, `ciSup_le`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_of_le_of_lt`, `lt_of_not_ge`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (34): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.continuousAt`, `Dense.induction`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isOpen_ball`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_fst`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `isClosed_le`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 344 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
