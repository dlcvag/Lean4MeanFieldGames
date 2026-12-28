---
note: "ABGU-Theorem-Linking-MFP-To-Potential"
lean_digest: "sha256:7c5138338e96b3236399f9973e991a39f5b8dc2946c4089d9e7eb15e9bbd3065"
---

<!-- generated:start -->
# Proof of Linking Lemma, from the game to the potential (Lemma 2.4 (ii))

The record of the Lean proof of [[ABGU-Theorem-Linking-MFP-To-Potential]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `RankingMFPChallenge.Theorems.linking_mfp_to_potential`, in `Papers.AlmadehBakaryanGomesUcer2026.LinkingConverse`

## Prerequisites

### Used in the statement

- [[ABGU-Boundary-Data]]
- [[ABGU-Lagrangian]]
- [[ABGU-Rectangle]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Reference-Potential]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Reconstructed-Value]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Hamiltonian-Momentum-Derivative-Bijective]]
- [[Rectangle-C2-Partial-Derivatives]]
- [[Rectangle-Parametric-Integrals]]
- [[Rectangle-Poincare-Lemma]]
- [[Rectangle-Slice-FTC]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (30): `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_zero`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos_iff_of_pos_right`, `div_self`, `le_abs_self`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_neg_of_neg_of_pos`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `one_mul`, `one_ne_zero`, `pow_one`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_ne_one`
- Mathlib.Analysis (21): `Asymptotics.isLittleO_iff`, `ContDiff.contDiffOn`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivAt.unique`, `contDiff_one_iff_deriv`, `contDiff_snd`, `exists_hasDerivAt_eq_slope`, `hasDerivAt_id`, `hasDerivAt_iff_isLittleO`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_prod`, `Set.mem_sdiff`, `Set.mem_univ`
- Mathlib.Logic (1): `Function.Bijective.existsUnique`
- Mathlib.MeasureTheory (4): `intervalIntegral.integral_congr`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`, `intervalIntegral.integral_zero`
- Mathlib.Order (24): `Eq.subset`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `IsGreatest.bddAbove`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_le`, `StrictMono.injective`, `StrictMono.orderIsoOfSurjective_self_symm_apply`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `ne_of_gt`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `Filter.Tendsto.abs`, `Filter.Tendsto.sub`, `Icc_mem_nhds`, `Ioo_mem_nhds`, `OrderIso.continuous`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `continuous_snd`, `eventually_lt_nhds`, `tendsto_const_nhds`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
