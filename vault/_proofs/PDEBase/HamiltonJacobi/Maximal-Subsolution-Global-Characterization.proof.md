---
note: "Maximal-Subsolution-Global-Characterization"
lean_digest: "sha256:2213856c93ce49d2e47042e573ea6353a3910b3c1247ce1505b74cb79fc901cc"
---

<!-- generated:start -->
# Proof of The maximal subsolution with a vertex is the supremum of global subsolutions

The record of the Lean proof of [[Maximal-Subsolution-Global-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.metricSubsolution_eq_sSup_punctured`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_punctured`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_bddAbove`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`
- `PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySubsolution`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Metric-Subsolution-Function]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_sub`, `add_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (7): `LipschitzWith.ae_differentiableAt`, `Real.norm_eq_abs`, `convex_univ`, `dist_sub_eq_dist_add_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`
- Mathlib.Basic (1): `exists_exists_and_eq_and`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.mem_image`, `Set.mem_univ`
- Mathlib.MeasureTheory (2): `MeasureTheory.Measure.addHaar_singleton`, `MeasureTheory.ae_iff`
- Mathlib.Order (11): `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `ciInf_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (30): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `IsOpen.prod`, `IsOpen.sdiff`, `LipschitzWith.continuous`, `Metric.isOpen_ball`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.sub`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_fst`, `continuous_iff_continuousAt`, `continuous_snd`, `isClosed_singleton`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_id`

The proof also uses 269 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
