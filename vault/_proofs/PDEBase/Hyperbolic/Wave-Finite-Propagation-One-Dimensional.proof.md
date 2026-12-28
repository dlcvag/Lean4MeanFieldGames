---
note: "Wave-Finite-Propagation-One-Dimensional"
lean_digest: "sha256:fa4150396dfebb35f2a8144934d422571eaa5a9fbe3e2acfc4fad5ed6976906e"
---

<!-- generated:start -->
# Proof of Finite propagation speed for the one-dimensional wave equation

The record of the Lean proof of [[Wave-Finite-Propagation-One-Dimensional]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.wave_finite_propagation`, in `PDEBase.Hyperbolic.WaveEnergy`

## Prerequisites

### Used in the statement

- [[Wave-Space-Time-Partial-Derivatives]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_le`, `add_zero`, `map_add`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_mul`, `one_mul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (34): `ContDiffOn.clm_apply`, `ContDiffOn.continuousOn`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContDiffWithinAt.isSymmSndFDerivWithinAt`, `DifferentiableOn.add`, `DifferentiableOn.continuousOn`, `DifferentiableOn.sub`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.congr_simp`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.const_add`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.prodMk`, `HasDerivWithinAt.sub_const`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsSymmSndFDerivWithinAt.eq`, `UniqueDiffOn.prod`, `contDiffOn_const`, `differentiableWithinAt_const`, `fderivWithin_clm_apply`, `fderivWithin_fun_add`, `fderivWithin_fun_const`, `fderivWithin_fun_sub`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `minSmoothness_of_isRCLikeNormedField`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (3): `intervalIntegrable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_zero`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`
- Mathlib.Topology (17): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousOn.comp`, `Icc_mem_nhds`, `IsClosed.closure_eq`, `Set.EqOn.of_subset_closure`, `closure_Ioi`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `interior_Ici'`, `interior_prod_eq`, `interior_univ`

The proof also uses 282 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
