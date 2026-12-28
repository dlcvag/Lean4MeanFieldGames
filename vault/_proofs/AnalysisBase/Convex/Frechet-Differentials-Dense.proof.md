---
note: "Frechet-Differentials-Dense"
lean_digest: "sha256:6463909255054b484efae05caba4f620628ad2746b2200f5562817efd1eb9e2f"
---

<!-- generated:start -->
# Proof of Density of the points with a nonempty Fréchet differential

The record of the Lean proof of [[Frechet-Differentials-Dense]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty`, in `AnalysisBase.Convex.FrechetDifferentialsDensity`
- `AnalysisBase.Convex.subset_closure_frechetSubdiff_nonempty`, in `AnalysisBase.Convex.FrechetDifferentialsDensity`
- `AnalysisBase.Convex.nonempty_frechetSuperdiff_nonempty`, in `AnalysisBase.Convex.FrechetDifferentialsDensity`
- `AnalysisBase.Convex.nonempty_frechetSubdiff_nonempty`, in `AnalysisBase.Convex.FrechetDifferentialsDensity`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_zero`, `div_pos`, `half_lt_self`, `half_pos`, `inv_anti₀`, `inv_inv`, `inv_pos`, `inv_pow`, `inv_strictAnti₀`, `le_abs_self`, `map_sub`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `pow_pos`, `smul_apply`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_lt_one`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (23): `Asymptotics.isLittleO_iff`, `Continuous.norm`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fun_sub`, `HasFDerivAt.sub_const`, `HasStrictFDerivAt.hasFDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `Real.sq_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_pos`, `Real.sqrt_sq`, `dist_eq_norm`, `hasDerivAt_inv`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasStrictFDerivAt_norm_sq`, `inner_neg_left`, `inner_smul_left`, `norm_nonneg`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_of_le_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `not_le`
- Mathlib.Topology (28): `Continuous.continuousAt`, `Continuous.pow`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.inv₀`, `ContinuousAt.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `continuousAt_const`, `continuous_const`, `continuous_const_add`, `continuous_id`, `dist_comm`

The proof also uses 349 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
