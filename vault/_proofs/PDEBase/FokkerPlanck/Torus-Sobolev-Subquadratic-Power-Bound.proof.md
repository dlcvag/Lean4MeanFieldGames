---
note: "Torus-Sobolev-Subquadratic-Power-Bound"
lean_digest: "sha256:2cb4ed1b7a386e1a16a7a1799b6f330fbb83f095a15888a69dff595d9064fa46"
---

<!-- generated:start -->
# Proof of Sobolev inequality on the torus with a subquadratic lower-order term

The record of the Lean proof of [[Torus-Sobolev-Subquadratic-Power-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.torus_sobolev_subquadratic_power_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Norm]]
- [[Torus-Sobolev-Embedding-Subcritical]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.single_le_sum`, `add_le_add`, `add_nonneg`, `div_lt_iff₀`, `div_one`, `div_pos`, `le_add_of_nonneg_right`, `lt_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Analysis (16): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.toReal_rpow`, `Real.geom_mean_le_arith_mean2_weighted`, `Real.mul_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (17): `ENNReal.mul_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_sub`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`, `Real.holderConjugate_iff`
- Mathlib.Data (4): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.MeasureTheory (9): `AEMeasurable.pow_const`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.eLpNorm_eq_eLpNorm'`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`
- Mathlib.Order (15): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_max_of_lt_left`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_le`, `ne_of_gt`, `ne_top_of_le_ne_top`

The proof also uses 378 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
