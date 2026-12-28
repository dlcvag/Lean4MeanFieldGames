---
note: "Orthogonal-Hyperplane-Splitting"
lean_digest: "sha256:4b1f431d4cd38a9a284d113be8dafdcff0cf25b83564bfd75e09ec6ab6c60099"
---

<!-- generated:start -->
# Proof of Orthogonal hyperplane splitting along a unit direction

The record of the Lean proof of [[Orthogonal-Hyperplane-Splitting]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_orthoEmbed_family`, in `AnalysisBase.Lp.HyperplaneSplitting`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Fin.sum_univ_succ`, `Finset.sum_congr`, `Fintype.sum_equiv`, `Real.ringHom_apply`, `RingHom.id_apply`, `add_tsub_cancel_right`, `add_zero`, `dite_mul`, `map_add`, `mul_comm`, `mul_dite`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg`, `neg_smul`, `neg_zero`, `one_mul`, `smul_neg`, `sub_eq_zero_of_eq`, `two_ne_zero`, `zero_add`, `zero_pow`
- Mathlib.Analysis (14): `EuclideanSpace.inner_single_left`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Submodule.reflection_sub`, `inner_neg_left`, `norm_neg`, `norm_nonneg`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (6): `Fin.cons_succ`, `Fin.cons_zero`, `Fin.insertNth_zero`, `Fin.succAbove_zero`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (11): `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `LinearIsometryEquiv.measurePreserving`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.trans_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp'`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.integral_prod`, `MeasureTheory.volume_preserving_arrowCongr'`, `MeasureTheory.volume_preserving_piFinSuccAbove`
- Mathlib.Order (1): `le_of_lt`

The proof also uses 372 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
