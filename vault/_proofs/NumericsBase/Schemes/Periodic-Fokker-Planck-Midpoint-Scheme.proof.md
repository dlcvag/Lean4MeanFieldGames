---
note: "Periodic-Fokker-Planck-Midpoint-Scheme"
lean_digest: "sha256:37aa51883f6c4f2396595acc2df4c06037fff049f760a942f92259bc17d65c72"
---

<!-- generated:start -->
# Proof of Adjointness, mass conservation, positivity and moment balances of the periodic Fokker-Planck midpoint scheme

The record of the Lean proof of [[Periodic-Fokker-Planck-Midpoint-Scheme]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.periodicFPMatrix_mulVec`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.periodicCentralDiff_laplacian_quad_interior`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.periodicFPOp_adjoint`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.sum_periodicFPOp`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.sum_col_periodicFPMatrix`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicFPMidpointStep.mass_eq`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicFPMidpointStep.half_nonneg`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicFPMidpointStep.nonneg`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.periodicGridViscosity_peclet`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicFPMidpointStep.firstMoment_balance`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicFPMidpointStep.secondMoment_balance`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicStrangStep2D.mass_eq`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.IsPeriodicStrangStep2D.nonneg`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.periodicFPMidpointStep_witness_positive`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`
- `NumericsBase.Schemes.periodicFPMidpointStep_witness_moments`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`

## Prerequisites

### Used in the statement

- [[Periodic-Fokker-Planck-Scheme]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (60): `CharP.cast_eq_zero`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_insert`, `Finset.sum_ite_eq'`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_singleton`, `Finset.sum_sub_distrib`, `Fintype.sum_equiv`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_mul`, `add_nonneg`, `add_sub_cancel_right`, `add_zero`, `div_le_div_iff₀`, `div_le_div_of_nonneg_right`, `div_ne_zero`, `div_one`, `div_pos`, `eq_neg_iff_add_eq_zero`, `eq_neg_of_add_eq_zero_left`, `half_pos`, `ite_mul`, `le_abs_self`, `mul_add`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_left_cancel₀`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_sub`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_pos`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `two_ne_zero`, `zero_add`
- Mathlib.Data (22): `Finite.exists_max`, `Finset.mem_univ`, `Matrix.add_mulVec`, `Matrix.mulVec.eq_1`, `Matrix.mulVec_mulVec`, `Matrix.mulVec_single`, `Matrix.mulVec_sub`, `Matrix.mulVec_zero`, `Matrix.one_apply_ne`, `Matrix.one_mulVec`, `Matrix.smul_mulVec`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_sub`, `Nat.cast_zero`, `ZMod.natCast_self`, `ZMod.natCast_val`, `ZMod.natCast_zmod_val`, `ZMod.val_lt`, `ZMod.val_natCast_of_lt`, `ZMod.val_zero`, `dotProduct.eq_1`
- Mathlib.LinearAlgebra (5): `Matrix.isUnit_iff_isUnit_det`, `Matrix.mulVec_injective_iff_isUnit`, `Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`, `Matrix.transpose_nonsing_inv`
- Mathlib.Order (12): `Eq.ge`, `Eq.le`, `LT.lt.le`, `LT.lt.ne'`, `le_antisymm`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`

The proof also uses 440 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
