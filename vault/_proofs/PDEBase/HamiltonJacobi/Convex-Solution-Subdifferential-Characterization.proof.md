---
note: "Convex-Solution-Subdifferential-Characterization"
lean_digest: "sha256:28a1298144390828f40dd353c3715cd3303681c37facc69178211f9291690f5f"
---

<!-- generated:start -->
# Proof of Lipschitz solutions of convex equations are characterized by their subdifferentials

The record of the Lean proof of [[Convex-Solution-Subdifferential-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex`, in `PDEBase.HamiltonJacobi.ConvexSolutions`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_neg`, `add_le_add`, `add_zero`, `map_neg`, `mul_one`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (9): `LinearIsometryEquiv.norm_map`, `LipschitzWith.ae_differentiableAt`, `convex_univ`, `dist_zero_right`, `fderiv_neg`, `gradient.eq_1`, `inner_neg_left`, `norm_fderiv_le_of_lipschitz`, `norm_neg`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (9): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_singleton`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.MeasureTheory (1): `MeasureTheory.Measure.dense_of_ae`
- Mathlib.Order (11): `Eq.ge`, `Eq.le`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `le_antisymm`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`
- Mathlib.Topology (23): `Continuous.abs`, `Continuous.mul`, `Dense.induction`, `Filter.Tendsto.add`, `LipschitzWith.continuous`, `LipschitzWith.uniformContinuous`, `UniformContinuous.comp`, `UniformContinuous.neg`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuous_const`, `dist_neg_neg`, `isClosed_le`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuousOn_iff_restrict`, `uniformContinuous_add`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 293 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
