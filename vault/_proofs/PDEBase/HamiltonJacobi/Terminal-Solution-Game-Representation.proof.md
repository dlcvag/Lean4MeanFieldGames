---
note: "Terminal-Solution-Game-Representation"
lean_digest: "sha256:fd39fcc39667436078e5e39be20250197584cffa0bc401e0b47190d9d6f797d6"
---

<!-- generated:start -->
# Proof of A Lipschitz solution of a terminal value problem is the lower value of a game

The record of the Lean proof of [[Terminal-Solution-Game-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue`, in `PDEBase.HamiltonJacobi.GameRepresentation`

## Prerequisites

### Used in the statement

- [[Differential-Game-Trajectory-Payoff]]
- [[Non-Anticipating-Strategy]]
- [[Differential-Game-Values]]
- [[Mathlib-Strong-Dual]]
- [[Terminal-Viscosity-Solution]]

### Used only in the proof

- [[Differential-Game-Data]]
- [[Notation]]
- [[Isaacs-Hamiltonians]]

## Theorems used in the proof

- [[Game-Values-Solve-Isaacs-Equations]]
- [[Lipschitz-Hamiltonian-Max-Min]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Pi.neg_apply`, `abs_le`, `abs_mul`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_one`, `inv_nonneg`, `map_neg`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_sub_neg`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (25): `ContDiff.differentiable`, `Continuous.inner`, `ContinuousLinearMap.opNorm_le_bound`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.neg`, `LinearIsometryEquiv.norm_map`, `Real.norm_eq_abs`, `abs_real_inner_le_norm`, `dist_eq_norm`, `hasDerivAt_id`, `hasFDerivAt_prodMk_right`, `inner_sub_left`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_zero`, `real_inner_comm`, `real_inner_smul_left`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (13): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `iInf_congr`, `iSup_congr`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `ne_of_gt`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.const_add`, `Continuous.const_smul`, `Continuous.fun_smul`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `IsLocalMin.neg`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Metric.mem_closedBall_self`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_snd`, `continuous_subtype_val`, `ge_of_tendsto`, `isCompact_iff_compactSpace`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 366 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
